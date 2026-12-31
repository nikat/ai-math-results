import MSSC.Rows
import MSSC.CountProducer

/-!
Division-free tagged replay. A batch may mix address lengths, masks and
kernel sizes. For each output and tag, the corrected count is nonnegative,
and is nonzero exactly when the tag occurs in at least one selected cell.
No stationary multiplicity is computed by the replay formula.
-/
namespace MSSC.RAM
open Mask Mixed Cells

/-- A row and the matching occurrences for each possible actual donor.
The caller supplies the interpretation of occurrences in the original
roles. Moving donors may contribute arbitrary spurious occurrences. -/
structure ReplayRow (α : Type) where
  bits : Nat
  outer : Type
  inner : Type
  D₀ : Addr bits → outer → Bool
  D₁ : Addr bits → inner → Bool
  lin₀ : LinearMask D₀
  lin₁ : LinearMask D₁
  B : Row outer inner
  J : Row outer inner
  eta : Addr bits
  kernel : DecidablePred (inKernel D₀ D₁ J)
  hits : Row outer inner → List α

namespace ReplayRow
variable {α : Type}

def genuine (c : ReplayRow α) : List α := c.hits (recipient c.D₀ c.B c.J c.eta)

def multiplicity (c : ReplayRow α) : Int :=
  letI := c.kernel
  addressSum c.bits (fun a => if inKernel c.D₀ c.D₁ c.J a then 1 else 0)

/-- Shared read minus the moving matches of the same donor score. -/
def corrected (c : ReplayRow α) (test : α → Bool) : Int :=
  letI := c.kernel
  let score := fun r => (↑((c.hits r).filter test).length : Int)
  addressSum c.bits (fun a =>
    score (donor c.D₀ c.D₁ (readRow c.D₁ c.B c.J c.eta) c.J a)) -
  addressSum c.bits (fun a => if inKernel c.D₀ c.D₁ c.J a then 0 else
    score (donor c.D₀ c.D₁ (recipient c.D₀ c.B c.J c.eta) c.J a))

theorem corrected_eq (c : ReplayRow α) (test : α → Bool) :
    c.corrected test = c.multiplicity * ↑(c.genuine.filter test).length := by
  letI := c.kernel
  exact mixed_row_corrected c.D₀ c.D₁ c.lin₀ c.lin₁ c.B c.J c.eta
    (fun r => ↑((c.hits r).filter test).length)

private theorem sum_le (m : Nat) (f : Addr m → Int) (cap : ∀ a, f a ≤ 1) :
    addressSum m f ≤ 2^m := by
  induction m with
  | zero => exact cap .nil
  | succ m ih =>
    have left := ih (fun a => f (.cons false a)) (fun a => cap _)
    have right := ih (fun a => f (.cons true a)) (fun a => cap _)
    rw [addressSum, Int.pow_succ]
    omega

theorem multiplicity_bounds (c : ReplayRow α) : 0 < c.multiplicity ∧ c.multiplicity ≤ 2^c.bits := by
  letI := c.kernel
  exact ⟨kernel_positive c.D₀ c.D₁ c.lin₀ c.lin₁ c.J, sum_le _ _ (by intro a; split <;> decide)⟩

def total (rows : List (ReplayRow α)) (test : α → Bool) : Int :=
  (rows.map (fun c => c.corrected test)).sum

theorem total_nonneg (rows : List (ReplayRow α)) (test : α → Bool) :
    0 ≤ total rows test := by
  induction rows with
  | nil => exact Int.le_refl _
  | cons c cs ih =>
    have h := Int.mul_nonneg (Int.le_of_lt c.multiplicity_bounds.1)
      (Int.natCast_nonneg (c.genuine.filter test).length)
    rw [← corrected_eq] at h
    exact Int.add_nonneg h ih

theorem total_ne_zero (rows : List (ReplayRow α)) (test : α → Bool) :
    total rows test ≠ 0 ↔ ∃ x ∈ (rows.map genuine).flatten, test x = true := by
  induction rows with
  | nil => simp [total]
  | cons c cs ih =>
    have head : c.corrected test ≠ 0 ↔ ∃ x ∈ c.genuine, test x = true := by
      rw [corrected_eq]
      constructor
      · intro h
        have ne : c.genuine.filter test ≠ [] := by
          intro zero; simp [zero] at h
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
        exact ⟨x,List.mem_filter.mp hx⟩
      · rintro ⟨x,hx,ht⟩
        have m := List.mem_filter.mpr ⟨hx,ht⟩
        have pos := List.length_pos_of_mem m
        exact Int.ne_of_gt (Int.mul_pos c.multiplicity_bounds.1 (by omega))
    have split : total (c :: cs) test ≠ 0 ↔ c.corrected test ≠ 0 ∨ total cs test ≠ 0 := by
      have a : 0 ≤ c.corrected test := by simpa [total] using total_nonneg [c] test
      have b := total_nonneg cs test
      change c.corrected test + total cs test ≠ 0 ↔ _
      omega
    rw [split, head, ih, List.map_cons, List.flatten_cons]
    simp only [List.mem_append]
    constructor
    · rintro (⟨x,m,k⟩ | ⟨x,m,k⟩)
      · exact ⟨x,Or.inl m,k⟩
      · exact ⟨x,Or.inr m,k⟩
    · rintro ⟨x,m|m,k⟩
      · exact Or.inl ⟨x,m,k⟩
      · exact Or.inr ⟨x,m,k⟩

/-- The stationary weight costs at most the maximum address length in
additional bits on the corrected sum. This bound excludes moving terms. -/
theorem total_bound (rows : List (ReplayRow α)) (test : α → Bool)
    (m : Nat) (cap : ∀ c ∈ rows, c.bits ≤ m) :
    total rows test ≤ 2^m * ↑(rows.map genuine).flatten.length := by
  induction rows with
  | nil => simp [total]
  | cons c cs ih =>
    have w := Int.le_trans c.multiplicity_bounds.2
      (show (2:Int)^c.bits ≤ 2^m by
        simpa using Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (cap c List.mem_cons_self)))
    have h := Int.mul_le_mul_of_nonneg_right w (Int.natCast_nonneg (c.genuine.filter test).length)
    have le := Int.ofNat_le.mpr (List.length_filter_le test c.genuine)
    have hc := Int.le_trans h (Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt (Int.pow_pos (by decide))))
    rw [← corrected_eq] at hc
    change c.corrected test + total cs test ≤ _
    rw [List.map_cons, List.flatten_cons, List.length_append, Int.natCast_add, Int.mul_add]
    exact Int.add_le_add hc (ih (fun d hd => cap d (List.mem_cons_of_mem _ hd)))

end ReplayRow


variable {n β : Nat} {f g : Table n}

/-- The genuine hits need to agree only on membership. Their order,
multiplicities, and grouping into rows may all differ. -/
def Replays (rows : List (ReplayRow (Cut n))) (cs : Groups (Cut n)) : Prop :=
  ∀ x, x ∈ (rows.map ReplayRow.genuine).flatten ↔ x ∈ cs.flatten

def replayCount (rows : List (ReplayRow (Cut n))) (i : Index n) (cost : Index n → Int)
    (b : Int) : Int :=
  ReplayRow.total rows (fun x => decide (x.1 = i ∧ cost x.2 = b))

theorem Replays.nonzero {rows : List (ReplayRow (Cut n))} {cs : Groups (Cut n)}
    (ok : Replays rows cs) (i : Index n) (cost : Index n → Int) (b : Int) :
    replayCount rows i cost b ≠ 0 ↔
      (project i cs).flatten.any (fun a => decide (cost a = b)) = true := by
  rw [replayCount, ReplayRow.total_ne_zero, List.any_eq_true]
  simp only [decide_eq_true_eq, mem_project]
  constructor
  · rintro ⟨⟨j,a⟩,hx,eq,hb⟩
    change j = i at eq
    subst j
    exact ⟨a,(ok _).mp hx,hb⟩
  · rintro ⟨a,hx,hb⟩
    exact ⟨(i,a),(ok _).mpr hx,rfl,hb⟩

/-- Reading one output coefficient from each of two tagged sums. -/
def replayFlags (rows : List (ReplayRow (Cut n))) (i : Index n) (cost : Index n → Int) :=
    (decide (replayCount rows i cost 0 ≠ 0), decide (replayCount rows i cost 1 ≠ 0))

theorem Replays.flags_eq {rows : List (ReplayRow (Cut n))} {cs : Groups (Cut n)}
    (ok : Replays rows cs) (i : Index n) (cost : Index n → Int) :
    replayFlags rows i cost = flags cost (project i cs) := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [replayFlags, flags, decide_eq_true_eq, ok.nonzero]

def retained (β : Nat) (f g : Table n) (cover : Cover (@Legal n)) (k : Nat)
    (h : Table n) : Groups (Cut n) :=
  let w := Greedy.inputForm β f g k (residual β f g k h)
  (passes (Greedy.trials w cover.groups) cover.groups).1

/-- At every bit, integer accumulation followed by nonzero tests recovers
both flags of the actual adaptive list filter. No division by a kernel. -/
theorem replay_greedy (β : Nat) (f g : Table n) (cover : Cover (@Legal n))
    (k : Nat) (h : Table n) {rows : List (ReplayRow (Cut n))}
    (ok : Replays rows (retained β f g cover k h)) (i : Index n) :
    replayFlags rows i (tags β f g k i) = Greedy.reportOnly β f g cover k h i :=
  ok.flags_eq _ _

/-- Connect the corrected sums, including their stationary factors, to
the two numerical slots consumed by the verified RAM normalization. -/
theorem countTape_of_replay {s : State} (cover : Cover (@Legal n))
    (hf : Bounded β f) (hg : Bounded β g)
    {rows : List (ReplayRow (Cut n))}
    (ok : Replays rows (retained β f g cover β (scan (Greedy.reportOnly β f g cover) β)))
    (pref : ∀ i : Index n, s.mem (recordAddr n i.val) =
        scan (Greedy.reportOnly β f g cover) β i)
    (counts : ∀ i : Index n, ∀ b : Nat, b < 2 →
        s.mem (recordAddr n i.val + 1 + b) = replayCount rows i (tags β f g β i) b) :
    CountTape s β f g := by
  have cert := Greedy.certified β f g cover
  constructor
  · simpa only [pref] using scan_half hf hg cert
  · intro i
    rw [pref, counts i 0 (by decide), ok.nonzero]
    exact (report_last hf hg cert i).1
  · intro i
    rw [pref, counts i 1 (by decide), ok.nonzero]
    exact (report_last hf hg cert i).2


/-- The row data used in a round may depend on the current prefix table. -/
abbrev ReplaySchedule (n : Nat) :=
  Nat → Table n → List (ReplayRow (Cut n))

def replayReport (β : Nat) (f g : Table n) (R : ReplaySchedule n) : Report n :=
  fun k h i => replayFlags (R k h) i (tags β f g k i)

/-- The obligation is only on states reached by the replay itself. -/
def ReplayValid (β : Nat) (f g : Table n) (cover : Cover (@Legal n))
    (R : ReplaySchedule n) : Prop :=
  ∀ k, k ≤ β →
    let h := scan (replayReport β f g R) k
    Replays (R k h) (retained β f g cover k h)

theorem ReplayValid.prefix_eq {cover : Cover (@Legal n)} {R : ReplaySchedule n}
    (ok : ReplayValid β f g cover R) (k : Nat) (hk : k ≤ β+1) :
    scan (replayReport β f g R) k = scan (Greedy.reportOnly β f g cover) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan_next,scan_next,← ih (by omega)]
    apply congrArg (update _)
    funext i
    exact replay_greedy β f g cover k _ (ok k (by omega)) i

theorem ReplayValid.result_eq {cover : Cover (@Legal n)} {R : ReplaySchedule n}
    (ok : ReplayValid β f g cover R) (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g R) = reference f g := by
  unfold result
  rw [ok.prefix_eq _ (Nat.le_refl _)]
  exact (Greedy.convolution β f g cover hf hg).eq_reference

/-- The arithmetic core may store the raw final sums. Its earlier scans
are justified by the same support condition used for the last round. -/
theorem ReplayValid.countTape {cover : Cover (@Legal n)} {R : ReplaySchedule n}
    (ok : ReplayValid β f g cover R) (hf : Bounded β f) (hg : Bounded β g)
    (s : State)
    (pref : ∀ i : Index n, s.mem (recordAddr n i.val) =
        scan (replayReport β f g R) β i)
    (counts : ∀ i : Index n, ∀ b : Nat, b < 2 →
        s.mem (recordAddr n i.val + 1 + b) =
        replayCount (R β (scan (replayReport β f g R) β)) i (tags β f g β i) b) :
    CountTape s β f g := by
  have last := ok β (Nat.le_refl _)
  dsimp only at last
  rw [ok.prefix_eq β (by omega)] at pref counts last
  exact countTape_of_replay cover hf hg last pref counts


/-- A cover-free verification criterion for the actual replay schedule.
Each genuine row has zero first moment, all its cuts are legal, and every
zero residual occurs. The condition is required only on lower bounds. -/
def MomentRows (β : Nat) (f g : Table n) (R : ReplaySchedule n) : Prop :=
  ∀ k, k ≤ β → ∀ h : Table n,
    (∀ x, Legal x → 0 ≤ residual β f g k h x) →
    (∀ c ∈ R k h, (∀ x ∈ c.genuine, Legal x) ∧
      (c.genuine.map (residual β f g k h)).sum = 0) ∧
    (∀ x, Legal x → residual β f g k h x = 0 →
      x ∈ ((R k h).map ReplayRow.genuine).flatten)

private theorem support_iff {α : Type} {valid : α → Prop} {r : α → Int}
    (cs : Groups α) (pos : ∀ x, valid x → 0 ≤ r x)
    (sound : ∀ c ∈ cs, (∀ x ∈ c, valid x) ∧ (c.map r).sum = 0)
    (keep : ∀ x, valid x → r x = 0 → x ∈ cs.flatten) (x : α) :
    x ∈ cs.flatten ↔ valid x ∧ r x = 0 := by
  constructor
  · intro hx
    obtain ⟨c,hc,mem⟩ := List.mem_flatten.mp hx
    obtain ⟨legal,sum⟩ := sound c hc
    exact ⟨legal x mem, zeroMoment c (fun y hy => pos y (legal y hy)) sum x mem⟩
  · exact fun h => keep x h.1 h.2

theorem MomentRows.matches {R : ReplaySchedule n}
    (ok : MomentRows β f g R) (cover : Cover (@Legal n)) {k : Nat} (hk : k ≤ β)
    (h : Table n) (pos : ∀ x, Legal x → 0 ≤ residual β f g k h x) :
    Replays (R k h) (retained β f g cover k h) := by
  obtain ⟨sound,keep⟩ := ok k hk h pos
  let w := Greedy.inputForm β f g k (residual β f g k h)
  let ts := Greedy.trials w cover.groups
  have eq : retained β f g cover k h = finish ts cover.groups :=
    (Greedy.complete w cover.groups).2.symm
  rw [eq]
  intro x
  apply Iff.trans _ (support_iff _ pos (finish_spec ts cover.groups cover.legal)
    (fun a ha hz => finish_keeps ts _ a (cover.complete a ha) hz) x).symm
  refine support_iff _ pos ?_ keep x
  intro c hc
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hc
  exact sound row mem

/-- No agreement with the trials chosen by the list algorithm is needed.
Compare at each reached prefix and use the prefix minimum to certify the
nonnegative sign needed in the following round. -/
theorem MomentRows.valid {R : ReplaySchedule n}
    (ok : MomentRows β f g R) (cover : Cover (@Legal n)) :
    ReplayValid β f g cover R := by
  let q := Greedy.reportOnly β f g cover
  let y := replayReport β f g R
  have pos (k : Nat) (hk : k ≤ β) :
      ∀ x, Legal x → 0 ≤ residual β f g k (scan q k) x := by
    rintro ⟨i,a⟩ ha
    have least := prefixMinimum (valid := Valid i)
      (e := signedDigits β f) (d := right β g i)
      (zeros := zeroFlags q i) (ones := oneFlags q i) k (hasCut i)
      (fun l _ j _ => digitAtBound (β+1) (f j + 2^β) l)
      (fun l _ j _ => digitAtBound (β+1) (g (other i j) + 2^β) l)
      (fun l hl => certified_rounds (Greedy.certified β f g cover) i l (by omega))
    rw [← scan_eq] at least
    exact Int.sub_nonneg_of_le (least.2 a ha)
  have agree (k : Nat) (hk : k ≤ β) : scan y k = scan q k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have prev : k ≤ β := by omega
      rw [scan_next, scan_next, ih prev]
      apply congrArg (update _)
      funext i
      exact replay_greedy β f g cover _ _ (ok.matches cover prev _ (pos k prev)) i
  intro k hk
  change Replays (R k (scan y k)) (retained β f g cover k (scan y k))
  rw [agree k hk]
  exact ok.matches cover hk _ (pos k hk)

theorem MomentRows.correct {R : ReplaySchedule n} (ok : MomentRows β f g R)
    (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g R) = reference f g :=
  (ok.valid (fullCover n)).result_eq hf hg


/-- End the arithmetic proof at the raw corrected sums. From this point
AtCounts.close and AtCounts.finish take over, including both RAM passes. -/
theorem MomentRows.atCounts {R : ReplaySchedule n} (ok : MomentRows β f g R)
    (hf : Bounded β f) (hg : Bounded β g) (core : Program) (steps : Nat)
    (written :
      let s := run core (initial n β f g) steps
      let h := scan (replayReport β f g R) β
      s.pc = core.length ∧ s.halted = false ∧ s.mem 0 = ↑n ∧ s.mem 1 = ↑β ∧
      (∀ i : Index n, s.mem (recordAddr n i.val) = h i) ∧
      (∀ i : Index n, ∀ b : Nat, b < 2 →
        s.mem (recordAddr n i.val + 1 + b) =
          replayCount (R β h) i (tags β f g β i) b)) :
    AtCounts core β f g steps := by
  obtain ⟨pc,live,size,bits,pref,counts⟩ := written
  exact ⟨pc, live, size, bits, (ok.valid (fullCover n)).countTape hf hg _ pref counts⟩

end MSSC.RAM
