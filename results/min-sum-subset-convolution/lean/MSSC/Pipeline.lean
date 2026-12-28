import MSSC.Cells
import MSSC.Filter
import MSSC.Reference

/-! Simultaneous refinement on a cover of all ordered cuts. A cell may
contain many original outputs when the roles have been permuted. The
projection is made only after closure on the full cell. -/
namespace MSSC.Mixed
open Cells
variable {n : Nat}

abbrev Cut (n : Nat) := Index n × Index n

def Legal (c : Cut n) : Prop := Valid c.1 c.2

def fullCover (n : Nat) : Cover (@Legal n) where
  groups := [(List.finRange (2^n)).flatMap fun s =>
    ((List.finRange (2^n)).filter (fun i => decide (Valid s i))).map (Prod.mk s)]
  legal := by
    intro c hc i hi
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨s, _, h⟩ := List.mem_flatMap.mp hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    change Valid s a
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  complete := by
    rintro ⟨s,a⟩ h
    simp [Legal] at h
    simp [List.mem_finRange, h]

def project (s : Index n) (cs : Groups (Cut n)) : Groups (Index n) :=
  cs.map (fun c => (c.filter (fun i => decide (i.1 = s))).map Prod.snd)

theorem mem_project {cs : Groups (Cut n)} {s a : Index n} :
    a ∈ (project s cs).flatten ↔ (s,a) ∈ cs.flatten := by
  constructor
  · intro h
    obtain ⟨c, hc, ha⟩ := List.mem_flatten.mp h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hin, eq⟩ := List.mem_filter.mp hxy
    have e : x = s := of_decide_eq_true eq
    subst x
    exact List.mem_flatten.mpr ⟨d, hd, hin⟩
  · intro h
    obtain ⟨d, hd, ha⟩ := List.mem_flatten.mp h
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩,
      List.mem_map.mpr ⟨(s,a), List.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩⟩

private theorem sumZero {α : Type} (c : List α) (r : α → Int)
    (h : ∀ i ∈ c, r i = 0) : (c.map r).sum = 0 := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rw [List.map_cons, List.sum_cons, h i (by simp), Int.zero_add]
    exact ih (fun j hj => h j (by simp [hj]))

theorem project_evidence {r : Cut n → Int} (cover : Cover (@Legal n))
    (trials : List (Trial r)) (pos : ∀ i, Legal i → 0 ≤ r i)
    (s : Index n) (cost : Index n → Int) :
    let cells := project s (finish trials cover.groups)
    let bits := flags cost cells
    CellEvidence (Valid s) (fun a => r (s,a)) cost bits.1 bits.2 cells := by
  have ok := finish_spec trials cover.groups cover.legal
  have every : ∀ c ∈ project s (finish trials cover.groups),
      ∀ a ∈ c, Valid s a ∧ r (s,a) = 0 := by
    intro c hc a ha
    obtain ⟨d, hd, hin⟩ := List.mem_flatten.mp
      (mem_project.mp (List.mem_flatten.mpr ⟨c, hc, ha⟩))
    obtain ⟨legal, moment⟩ := ok d hd
    exact ⟨legal _ hin, zeroMoment d (fun i hi => pos i (legal i hi)) moment _ hin⟩
  exact ⟨fun c hc a ha => (every c hc a ha).1,
    fun a hv hz => mem_project.mpr
      (finish_keeps trials _ (s,a) (cover.complete _ hv) hz),
    fun c hc => sumZero _ _ (fun a ha => (every c hc a ha).2), rfl, rfl⟩

structure Coordinate where
  p : Int
  q : Int
  a : Int
  hp : 0 < p
  hq : 0 < q

/-- The identity on genuine cuts allows permutations and cancelling tags. -/
structure Form {α : Type} (r : α → Int) where
  x : α → Int
  y : α → Int
  z : α → Int
  eq : ∀ i, x i + y i - z i = r i

def screen {α : Type} {r : α → Int} (w : Form r) (digits : List Coordinate) :
    Trial r where
  keep i := digits.all fun d =>
    decide (Filter.Pass d.p d.q d.a (w.x i) (w.y i) (w.z i))
  preserves := by
    intro i h
    have e := w.eq i
    apply List.all_eq_true.mpr
    intro d _
    exact decide_eq_true (Filter.noFalseNegative d.hp d.hq (by omega))


abbrev Answers (n : Nat) := Index n → Bool × Bool

/-- A round takes a prefix length and the current table. -/
abbrev Report (n : Nat) := Nat → Table n → Answers n

def update (h : Table n) (a : Answers n) : Table n :=
  fun s => 2 * h s + digitChoice (a s).1 (a s).2

def scanVec (q : Report n) : Nat → Vector Int (2^n)
  | 0 => Vector.ofFn (fun _ => 0)
  | k+1 =>
    let old := scanVec q k
    let h : Table n := fun i => old[i.val]
    Vector.ofFn (update h (q k h))

def scan (q : Report n) (k : Nat) : Table n :=
  fun s => (scanVec q k)[s.val]

theorem scan_next (q : Report n) (k : Nat) :
    scan q (k+1) = update (scan q k) (q k (scan q k)) := by
  funext s
  simp only [scan, scanVec, Vector.getElem_ofFn]
  rfl

def zeroFlags (q : Report n) : Flags n := fun s k => (q k (scan q k) s).1
def oneFlags (q : Report n) : Flags n := fun s k => (q k (scan q k) s).2

def result (β : Nat) (q : Report n) : Table n :=
  fun s => scan q (β+1) s - 2^(β+1)

theorem scan_eq (q : Report n) (s : Index n) (k : Nat) :
    scan q k s = trackedValue (zeroFlags q s) (oneFlags q s) k := by
  induction k with
  | zero => simp [scan, scanVec, trackedValue]
  | succ k ih =>
    rw [scan_next]
    change 2 * scan q k s + digitChoice (zeroFlags q s k) (oneFlags q s k) = _
    rw [ih, trackedValue]

theorem result_eq (β : Nat) (q : Report n) :
    result β q = recover β (zeroFlags q) (oneFlags q) := by
  funext s
  unfold result recover
  rw [scan_eq]

variable (β : Nat) (f g : Table n)

def right (s : Index n) := signedDigits β (fun a => g (other s a))

def residual (k : Nat) (h : Table n) (i : Cut n) :=
  slack (signedDigits β f) (right β g i.1) k (h i.1) i.2

def tags (k : Nat) (s : Index n) : Index n → Int :=
  tag (signedDigits β f) (right β g s) k

/-- This interface permits adaptive choices using the previous table. -/
structure Plan (n : Nat) where
  cover : Nat → Table n → Cover (@Legal n)
  trials : Nat → Table n → (r : Cut n → Int) → List (Trial r)

def report (P : Plan n) : Report n :=
  fun k h s => flags (tags β f g k s)
    (project s (finish (P.trials k h (residual β f g k h)) (P.cover k h).groups))

/-- The condition needs to hold only on prefix-minimum tables. -/
def Local (q : Report n) : Prop :=
  ∀ k, k < β+1 → ∀ h : Table n,
    (∀ i, Legal i → 0 ≤ residual β f g k h i) →
      ∀ s, ∃ cells, CellEvidence (Valid s) (fun a => residual β f g k h (s,a))
        (tags β f g k s) (q k h s).1 (q k h s).2 cells

theorem report_local (P : Plan n) : Local β f g (report β f g P) := by
  intro k _ h pos s
  exact ⟨_, project_evidence (P.cover k h) (P.trials k h _) pos s (tags β f g k s)⟩


theorem local_certified {q : Report n} (cert : Local β f g q) :
    Certified β f g (zeroFlags q) (oneFlags q) := by
  let e := signedDigits β f
  let d := right β g
  let z := zeroFlags q
  let o := oneFlags q
  have current (k : Nat) (hk : k < β+1)
      (earlier : ∀ l, l < k → ∀ s, RoundCorrect (Valid s) e (d s) (z s) (o s) l)
      (s : Index n) :
      MinimumOn (Valid s) (fun a => prefixValue e k a + prefixValue (d s) k a)
        (scan q k s) := by
    rw [scan_eq]
    exact prefixMinimum (zeros := z s) (ones := o s) k (hasCut s)
      (fun j _ a _ => digitAtBound (β+1) (f a + 2^β) j)
      (fun j _ a _ => digitAtBound (β+1) (g (other s a) + 2^β) j)
      (fun l hl => earlier l hl s)
  have ev (k : Nat) (hk : k < β+1)
      (earlier : ∀ l, l < k → ∀ s, RoundCorrect (Valid s) e (d s) (z s) (o s) l)
      (s : Index n) :
      ∃ cells, CellEvidence (Valid s) (slack e (d s) k (scan q k s))
        (tag e (d s) k) (z s k) (o s k) cells := by
    apply cert k hk (scan q k) _ s
    rintro ⟨x,a⟩ ha
    exact Int.sub_nonneg_of_le ((current k hk earlier x).2 a ha)
  have rounds : ∀ k, k < β+1 →
      ∀ s, RoundCorrect (Valid s) e (d s) (z s) (o s) k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk s
      have prev := fun l (hl : l < k) => ih l hl (by omega)
      obtain ⟨cells, proof⟩ := ev k hk prev s
      have h := current k hk prev s
      rw [scan_eq] at proof h
      constructor
      · rw [proof.readZero]
        exact cellsReport h proof 0
      · rw [proof.readOne]
        exact cellsReport h proof 1
  intro s k hk
  have proof := ev k hk (fun l _ => rounds l (by omega)) s
  rw [scan_eq] at proof
  exact proof

theorem report_certified (P : Plan n) :
    Certified β f g (zeroFlags (report β f g P)) (oneFlags (report β f g P)) :=
  local_certified β f g (report_local β f g P)

theorem correct (P : Plan n) (hf : Bounded β f) (hg : Bounded β g) :
    result β (report β f g P) = reference f g := by
  rw [result_eq]
  exact certified_eq_reference hf hg (report_certified β f g P)


/-- For each choice of actual operands and any supplied filter digits, use
the third operand determined by the residual. -/
def modular (covers : Nat → Table n → Cover (@Legal n))
    (x y : Nat → Table n → Cut n → Int)
    (choices : Nat → Table n → List (List Coordinate)) : Plan n where
  cover := covers
  trials k h r :=
    let w : Form r := ⟨x k h, y k h, fun i => x k h i + y k h i - r i, by intro i; omega⟩
    (choices k h).map (screen w)

def simple (digits : List (List Coordinate)) : Plan n :=
  modular (fun _ _ => fullCover n)
    (fun k _ i => prefixValue (signedDigits β f) k i.2)
    (fun k _ i => prefixValue (right β g i.1) k i.2)
    (fun _ _ => digits)

theorem certificate_iff (out : Table n) (hf : Bounded β f) (hg : Bounded β g) :
    (∃ z o, out = recover β z o ∧ Certified β f g z o) ↔ Convolution f g out := by
  constructor
  · rintro ⟨z, o, rfl, h⟩
    exact certifiedConvolution hf hg h
  · intro h
    let plan := simple β f g []
    refine ⟨_, _, ?_, report_certified β f g plan⟩
    rw [← result_eq, correct β f g plan hf hg]
    exact h.eq_reference

/-- The table produced by the modular filter agrees with direct enumeration,
even if some supplied trial keeps all cuts and some groups need a final scan. -/
theorem modular_correct (digits : List (List Coordinate)) (hf : Bounded β f) (hg : Bounded β g) :
    result β (report β f g (simple β f g digits)) = reference f g :=
  correct β f g _ hf hg

end MSSC.Mixed
