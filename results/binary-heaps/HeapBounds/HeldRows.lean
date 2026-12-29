import HeapBounds.HeldSlots

/-!
# Actual conditional steps at each paid branch

A table has two T rows and three rows for each possible U orientation.
The comparison count and marked output in each row come from the same
run. We reconstruct the real step by mixing these conditional steps,
with the weights and initial charge used by the 31-key ledger.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete Encoding
open scoped Classical
noncomputable section

abbrev Row := Step thirtyOne.S 15

structure TripleRow where
  guard : Row
  middle : Row
  low : Row

structure Table where
  highT : Row
  lowT : Row
  skip : TripleRow
  left : TripleRow
  right : TripleRow

def TripleRow.run (q : TripleRow) :=
  Step.mix (Prob.reciprocal 30) q.guard (Step.mix (Prob.reciprocal 15) q.middle q.low)

def Table.t (q : Table) :=
  Step.mix (Prob.reciprocal 30) q.highT q.lowT

def Table.u (q : Table) (c : ℕ) :=
  if c = 18 then q.skip.run
  else if c < 25 then Step.mix Prob.half q.left.run q.right.run
  else q.left.run

def Table.run (q : Table) (c : ℕ) : Step thirtyOne.S 17 :=
  (Step.mix tWeight q.t (q.u c)).pay (u := 2) (Boundary.Paid.initial c)
    (by unfold Boundary.Paid.initial; split_ifs <;> norm_num)

theorem Table.price (q : Table) (c : ℕ) (f : thirtyOne.S → ℝ) :
    (q.run c).price f =
      Boundary.Paid.initial c + tWeight.combine (q.t.price f) ((q.u c).price f) := by
  rw [← Step.mix_price]
  simp only [Table.run,Step.price,Step.pay]
  ring

def Bound (q : Prog) := ∀ σ : Ranks 31, q.cost (value σ) ≤ 15

theorem bound_emits {q : Cmd Heap} (h : ∀ v, Emits v 14 q) : Bound (q finish) := by
  intro σ
  obtain ⟨a,l,e,b⟩ := h (value σ)
  rw [e.cost,finish,Prog.cost,add_zero]
  omega

theorem bound_t (z : Staged) : Bound (tPlan z) := by
  let f : Block → Cmd Heap :=
    fun t k => regular z.x z.held.win.root z.held.alt.root (attach z k) t
  apply bound_emits (q := fun k => z.insert fun t => f t k)
  intro v
  have bound (t : Block) : Emits v 10 (f t) := Emits.regular_resume z t
  unfold Staged.insert
  exact Emits.gt (Emits.plan7 bound _ _ _) (Emits.plan7 bound _ _ _)

theorem bound_skip (z : Staged) : Bound (skipPlan z) :=
  bound_emits (q := partnerInsert z.x z.y true (.ready z.ready) z.held.win z.held.alt)
    (fun _ => Emits.open_side)

theorem bound_orient (z : Staged) (w b : Block) : Bound (orientPlan z w b) := by
  unfold orientPlan
  split
  · exact bound_emits (q := partnerInsert z.x z.y true
      (.node z.ready.root .D (.seven w) (.seven b)) z.held.win z.held.alt)
      (fun _ => Emits.open_side)
  · exact bound_emits (q := partnerInsert z.x z.y (decide (kind w = 3))
      (.node z.ready.root .D (.seven z.held.win) (.seven z.held.alt)) w b)
      (fun _ => Emits.open_side)

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))

/-- An unused row has zero fee and a fixed output. Active rows always
have nonempty supports by the slot counts. -/
def observed (s : Sample) {q : Prog} (b : Bound q) : Row :=
  if ne : s.Nonempty then
    { out := (rankSet s ne).map fun σ => read31 (actualRun lab σ).output
      fee := (rankSet s ne).eval fun σ => q.cost (value σ)
      cap := (rankSet s ne).bounds fun σ =>
        ⟨Nat.cast_nonneg _,by exact_mod_cast b σ⟩ }
  else (Step.pure (read31 (.tip 0))).lift (by decide)

theorem observed_price {s : Sample} (hs : s.Nonempty) {q : Prog} (b : Bound q)
    (f : thirtyOne.S → ℝ) :
    (observed lab s b).price f = avg s (rate q (marked lab f)) := by
  rw [observed,dite_eq_left hs]
  exact ((rankSet s hs).add (fun σ => (q.cost (value σ) : ℝ)) (marked lab f)).symm

def three (s : Sample) (x u w : ℕ) {q : Prog} (b : Bound q) : TripleRow where
  guard := observed lab (high s x u) b
  middle := observed lab (high (low s x u) x w) b
  low := observed lab (low (low s x u) x w) b

theorem nonempty_split {s : Sample} {x r n : ℕ} (hs : s.Nonempty)
    (hn : 1 < n) (count : n * (high s x r).card = s.card) :
    (high s x r).Nonempty ∧ (low s x r).Nonempty := by
  have ne := card_pos.mpr hs
  have part : (high s x r).card + (low s x r).card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ r)
  have h : 0 < (high s x r).card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at count
    omega
  have m := Nat.mul_lt_mul_of_pos_right hn h
  rw [one_mul,count] at m
  exact ⟨card_pos.mp h, card_pos.mp (by omega)⟩

theorem three_price {s : Sample} {x u w : ℕ} (a : Slots s x u w) {q : Prog} (b : Bound q)
    (f : thirtyOne.S → ℝ) :
    (three lab s x u w b).run.price f = avg s (rate q (marked lab f)) := by
  obtain ⟨gh,gn⟩ := nonempty_split a.exists_rank (by decide) a.guard
  obtain ⟨mh,ml⟩ := nonempty_split gn (by decide) a.middle
  rw [a.eval]
  simp only [TripleRow.run,three,Step.mix_price,observed_price lab gh,observed_price lab mh,
    observed_price lab ml]

variable {p : Prog} {h : Log} {z : Staged} {v : Val}
  (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

def physical (D : Frame p h) (z : Staged) : Table where
  highT := observed lab (high (onT D) D.x D.t) (bound_t z)
  lowT := observed lab (low (onT D) D.x D.t) (bound_t z)
  skip := three lab (onU D) D.x D.u z.held.win.root (bound_skip z)
  left := three lab (if z.ready.code < 25 then selectL z (onU D) else onU D)
    D.x D.u (opened z z.ready.first) (bound_orient z z.ready.first z.ready.other)
  right := three lab (selectR z (onU D)) D.x D.u (opened z z.ready.other)
    (bound_orient z z.ready.other z.ready.first)

theorem priceT (D : Frame p h) (z : Staged) (f : thirtyOne.S → ℝ) :
    (physical lab D z).t.price f = avg (onT D) (rate (tPlan z) (marked lab f)) := by
  obtain ⟨a,b⟩ := nonempty_split (both D).1 (by decide) (guardT_count D)
  rw [t_eval]
  simp only [Table.t,physical,Step.mix_price,observed_price lab a,observed_price lab b]

include e in
theorem priceU (f : thirtyOne.S → ℝ) :
    ((physical lab (u.frame seen) z).u z.ready.code).price f =
      afterU z (onU (u.frame seen)) (marked lab f) := by
  unfold Table.u afterU
  by_cases m : z.ready.code = 18
  · simp only [m,ite_true]
    exact three_price lab (skipped u seen) (bound_skip z) f
  simp only [ite_eq_right m]
  by_cases a : z.ready.code < 25
  · obtain ⟨l,r⟩ := unknown e u seen ((unexposed _).mp a)
    simp only [a,ite_true,physical,Step.mix_price]
    exact congrArg₂ Prob.half.combine
      (three_price lab l (bound_orient z z.ready.first z.ready.other) f)
      (three_price lab r (bound_orient z z.ready.other z.ready.first) f)
  · simp only [ite_eq_right a,physical]
    have dir : z.ready.known := by
      cases k : z.ready.known with
      | true => rfl
      | false => exact False.elim (a ((unexposed _).mpr k))
    exact three_price lab (known u seen dir) (bound_orient z z.ready.first z.ready.other) f

variable {σ : Ranks 31} (exec : Executes i.make (value σ) h z)

theorem reconstructed_price (f : thirtyOne.S → ℝ) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec)).price f =
      ((physical lab (u.frame (reach exec u stop)) z).run z.ready.code).price f := by
  rw [joint_split u lab exec,Table.price,priceT,priceU lab exec u (reach exec u stop)]

theorem step_ext {n : ℕ} {S : Type} {a b : Step S n}
    (h : ∀ f, a.price f = b.price f) : a = b := by
  have fee : a.fee = b.fee := by
    have z := h (fun _ => 0)
    simpa only [Step.price,Dist.const,add_zero] using z
  have out : a.out.eval = b.out.eval := by
    funext f
    have u := h f
    rw [Step.price,Step.price,fee] at u
    exact add_left_cancel u
  have same : a.out = b.out := by
    generalize a.out = x at *
    generalize b.out = y at *
    cases x; cases y; congr
  cases a; cases b; congr

theorem reconstructed :
    actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec) =
      (physical lab (u.frame (reach exec u stop)) z).run z.ready.code :=
  step_ext (reconstructed_price lab u exec)

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.reconstructed_price
#print axioms HeapBounds.HeldVisit.Posterior.reconstructed
