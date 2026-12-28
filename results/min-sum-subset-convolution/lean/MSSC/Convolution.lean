import MSSC.Digits

/-! A certificate can contain repeated occurrences. Its lists need not be
materialized by a fast implementation. -/
namespace MSSC
abbrev Index (n : Nat) := Fin (2 ^ n)
abbrev Table (n : Nat) := Index n → Int
variable {n : Nat}

def Valid (s a : Index n) : Prop := a.val &&& s.val = a.val

instance (s a : Index n) : Decidable (Valid s a) :=
  inferInstanceAs (Decidable (a.val &&& s.val = a.val))

/-- On a valid submask subtraction involves no borrow. -/
def other (s a : Index n) : Index n :=
  ⟨s.val - a.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) s.isLt⟩

theorem hasCut (s : Index n) : ∃ a, Valid s a := ⟨s, Nat.and_self s.val⟩

def Bounded (β : Nat) (f : Table n) : Prop :=
  ∀ a, -(2 ^ β) < f a ∧ f a < 2 ^ β

def Convolution (f g out : Table n) : Prop :=
  ∀ s, MinimumOn (Valid s) (fun a => f a + g (other s a)) (out s)

def slack {α : Type} (e d : Nat → α → Int) (k : Nat) (h : Int) (a : α) : Int :=
  prefixValue e k a + prefixValue d k a - h

def tag {α : Type} (e d : Nat → α → Int) (k : Nat) (a : α) : Int :=
  e k a + d k a

structure CellEvidence {α : Type} (valid : α → Prop) (r cost : α → Int)
    (zero one : Bool) (cells : List (List α)) : Prop where
  legal : ∀ c ∈ cells, ∀ i ∈ c, valid i
  cover : ∀ i, valid i → r i = 0 → i ∈ cells.flatten
  moment : ∀ c ∈ cells, (c.map r).sum = 0
  readZero : zero = cells.flatten.any (fun i => decide (cost i = 0))
  readOne : one = cells.flatten.any (fun i => decide (cost i = 1))

theorem nonnegativeSum {α : Type} {r : α → Int} (xs : List α)
    (pos : ∀ i ∈ xs, 0 ≤ r i) : 0 ≤ (xs.map r).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (pos a (by simp)) (ih (fun i hi => pos i (by simp [hi])))

theorem zeroMoment {α : Type} {r : α → Int} (xs : List α)
    (pos : ∀ i ∈ xs, 0 ≤ r i) (hz : (xs.map r).sum = 0) :
    ∀ i ∈ xs, r i = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons] at hz
    have ha := pos a (by simp)
    have tail : ∀ i ∈ xs, 0 ≤ r i := fun i hi => pos i (by simp [hi])
    have ht := nonnegativeSum xs tail
    intro i hi
    rcases List.mem_cons.mp hi with h|h
    · subst i
      omega
    · exact ih tail (by omega) i h

theorem cellsReport {α : Type} {valid : α → Prop} {e d : Nat → α → Int}
    {z o : Bool} {h : Int} {k : Nat} {cells : List (List α)}
    (least : MinimumOn valid (fun i => prefixValue e k i + prefixValue d k i) h)
    (ev : CellEvidence valid (slack e d k h) (tag e d k) z o cells)
    (b : Int) :
    Reports (fun i => valid i ∧ prefixValue e k i + prefixValue d k i = h)
      (tag e d k) b (cells.flatten.any fun i => decide (tag e d k i = b)) := by
  unfold Reports
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hb⟩
    obtain ⟨c, hc, hin⟩ := List.mem_flatten.mp hi
    have pos : ∀ a ∈ c, 0 ≤ slack e d k h a := by
      intro a ha
      have : h ≤ prefixValue e k a + prefixValue d k a := least.2 a (ev.legal c hc a ha)
      unfold slack
      omega
    have eq := zeroMoment c pos (ev.moment c hc) i hin
    unfold slack at eq
    exact ⟨i, ⟨ev.legal c hc i hin, by omega⟩, of_decide_eq_true hb⟩
  · rintro ⟨i, ⟨hi, heq⟩, hb⟩
    exact ⟨i, ev.cover i hi (by simp [slack, heq]), decide_eq_true hb⟩

abbrev Flags (n : Nat) := Index n → Nat → Bool

def Certified (β : Nat) (f g : Table n) (z o : Flags n) : Prop :=
  ∀ (s : Index n) (k : Nat), k < β + 1 →
    let e := signedDigits β f
    let d := signedDigits β (fun a => g (other s a))
    ∃ cells, CellEvidence (Valid s) (slack e d k (trackedValue (z s) (o s) k))
      (tag e d k) (z s k) (o s k) cells

def recover (β : Nat) (z o : Flags n) : Table n :=
  fun s => trackedValue (z s) (o s) (β+1) - 2 ^ (β+1)

theorem certifiedConvolution {β : Nat} {f g : Table n} {z o : Flags n}
    (hf : Bounded β f) (hg : Bounded β g) (ev : Certified β f g z o) :
    Convolution f g (recover β z o) := by
  intro s
  let e := signedDigits β f
  let d := signedDigits β (fun a => g (other s a))
  refine boundedSignedMinimum (valid := Valid s) (f := f) (g := fun a => g (other s a))
    (zeros := z s) (ones := o s) β (hasCut s)
    (fun i _ => ⟨Int.le_of_lt (hf i).1, (hf i).2⟩)
    (fun i _ => ⟨Int.le_of_lt (hg _).1, (hg _).2⟩) ?_
  change ∀ k, k < β + 1 → RoundCorrect (Valid s) e d (z s) (o s) k
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have current := prefixMinimum (e := e) (d := d) (zeros := z s) (ones := o s)
      k (hasCut s) (fun l _ i _ => digitAtBound (β+1) (f i + 2^β) l)
      (fun l _ i _ => digitAtBound (β+1) (g (other s i) + 2^β) l)
      (fun l hl => ih l hl (by omega))
    obtain ⟨cells, proof⟩ := ev s k hk
    constructor
    · rw [proof.readZero]
      exact cellsReport current proof 0
    · rw [proof.readOne]
      exact cellsReport current proof 1

end MSSC
