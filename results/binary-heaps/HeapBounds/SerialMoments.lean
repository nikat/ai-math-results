import HeapBounds.SerialGuard
import HeapBounds.AdaptiveHigh

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! A moment table has four populations, each measured before and
after repeated sealed low calls on that child only. The two populations
of a selected pair are multiplied before normalizing. -/
open HeapBounds.Truncation.Concrete.Count.Adaptive (Family)

inductive Tag
  | unit | fee | reg | h0 | h1 | h2 | t0 | t1 | t2

def value : Tag → S31 → ℝ
  | .unit => fun _ => 1
  | .fee => fee
  | .reg => regular
  | .h0 => read 0
  | .h1 => read 1
  | .h2 => read 2
  | .t0 => terminal 0
  | .t1 => terminal 1
  | .t2 => terminal 2

def factor (i : ℕ) (z : Tag) : Adaptive.Pay :=
  fun x => advance (value z) i (.inl x)

abbrev Table := Family → ℕ → Tag → ℤ
def Valid (v : Table) (d : ℤ) := ∀ c i, i ≤ 8 → ∀ z,
    (v c i z : ℝ) = d * Adaptive.measure c (factor i z)

def packed (v : Table) (i j : ℕ) (a b : Tag) : ℤ :=
  2*v .picked i a*v .opened j b + 311*v .winner i a*v .loser j b

def mass (v : Table) (rev : Bool) (i j : ℕ) (a b : Tag) : ℤ :=
  if rev then packed v j i b a else packed v i j a b

def den (v : Table) := packed v 0 0 .unit .unit

abbrev Law := Dist (S31 × S31)
def initial : Law := first5.map (fun t => (.inl t.1,.inl t.2))
def switch (p : Law) : Law := p.map Prod.swap
def move (p : Law) : Law := p.bind fun t => (P t.1).map (fun x => (x,t.2))

def Aligned (v : Table) (rev : Bool) (i j : ℕ) (p : Law) :=
  ∀ h k, i+h ≤ 8 → j+k ≤ 8 → ∀ a b,
    (mass v rev (i+h) (j+k) a b : ℝ) =
      den v * p.eval (fun t => advance (value a) h t.1 * advance (value b) k t.2)

variable {v : Table} {d : ℤ} {rev : Bool} {i j : ℕ} {p : Law}

theorem Valid.packed_eq (h : Valid v d) (hi : i ≤ 8) (hj : j ≤ 8) (a b : Tag) :
    (packed v i j a b : ℝ) = d*d*Adaptive.mass (factor i a) (factor j b) := by
  unfold packed
  push_cast
  rw [h _ _ hi,h _ _ hj,h _ _ hi,h _ _ hj]
  simp only [Adaptive.measure,Adaptive.mass]
  ring

theorem Valid.den_eq (h : Valid v d) :
    (den v : ℝ) = d*d*Adaptive.total :=
  h.packed_eq (i:=0) (j:=0) (by decide) (by decide) .unit .unit

theorem Valid.start (h : Valid v d) : Aligned v false 0 0 initial := by
  intro i j hi hj a b
  change (packed v (0+i) (0+j) a b : ℝ) = _
  rw [h.packed_eq hi hj,h.den_eq,← Adaptive.product _ _ Adaptive.total_pos]
  simp only [Nat.zero_add]
  change _ = (d:ℝ)*d*Adaptive.total*
    first5.eval (fun t => factor i a t.1 * factor j b t.2)
  ring

theorem Aligned.swap (h : Aligned v rev i j p) : Aligned v (!rev) j i (switch p) := by
  intro k l hk hl a b
  have e := h l k hl hk b a
  have h' : mass v (!rev) (j+k) (i+l) a b = mass v rev (i+l) (j+k) b a := by cases rev <;> rfl
  rw [h',e]
  change _ = (den v : ℝ) * p.eval (fun t =>
    advance (value a) k t.2 * advance (value b) l t.1)
  simp only [mul_comm]

theorem Aligned.next (h : Aligned v rev i j p) : Aligned v rev (i+1) j (move p) := by
  intro k l hk hl a b
  rw [Nat.add_right_comm,Nat.add_assoc]
  rw [h (k+1) l (by omega) hl,advance]
  change _ = (den v : ℝ) * p.eval (fun t => (P t.1).eval (fun x =>
    advance (value a) k x * advance (value b) l t.2))
  simp only [Dist.scale_right]

theorem Aligned.get (h : Aligned v rev i j p) (hi : i ≤ 8) (hj : j ≤ 8) (a b : Tag) :
    (mass v rev i j a b : ℝ) = den v * p.eval (fun t => value a t.1 * value b t.2) :=
  h 0 0 hi hj a b

theorem Aligned.left (h : Aligned v rev i j p) (hi : i ≤ 8) (hj : j ≤ 8) (a : Tag) :
    (mass v rev i j a .unit : ℝ) = den v * p.eval (fun t => value a t.1) := by
  simpa [value] using h.get hi hj a .unit

theorem Aligned.right (h : Aligned v rev i j p) (hi : i ≤ 8) (hj : j ≤ 8) (b : Tag) :
    (mass v rev i j .unit b : ℝ) = den v * p.eval (fun t => value b t.2) := by
  simpa [value] using h.get hi hj .unit b

end
end HeapBounds.Truncation.Concrete.Count.Serial
