import HeapBounds.OrdinaryIdentity

/-! One marginal table suffices for both independent products. In the
ordinary calculation the first two slots refer to the matched classes
and the third to the residual class. The fourth slot is unused. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Plain
open Boundary
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
set_option Elab.async false

def measure (c : Adaptive.Family) (i : ℕ) (z : Tag) : ℝ :=
  match c with
  | .picked => leftSide.eval (factor i z)
  | .opened => rightSide.eval (factor i z)
  | .winner => residual.eval (advance (value z) i)
  | .loser => 0

def Valid (v : Table) (d : ℤ) := ∀ c i, i ≤ 8 → ∀ z, (v c i z : ℝ) = d * measure c i z

def make (v : Table) (c e : Adaptive.Family) : Table
  | .picked => v c
  | .opened => v e
  | _ => fun _ _ => 0

def selectedTable (v : Table) := make v .picked .opened
def basicTable (v : Table) := make v .winner .winner

variable {v : Table} {d : ℤ}
theorem Valid.packed (h : Valid v d) (c e : Adaptive.Family) {i j : ℕ}
    (hi : i ≤ 8) (hj : j ≤ 8) (a b : Tag) :
    (Serial.packed (make v c e) i j a b : ℝ) =
      2*d*d*(measure c i a * measure e j b) := by
  simp only [Serial.packed,make]
  push_cast
  rw [h _ _ hi,h _ _ hj]
  ring

theorem Valid.selectedDen (h : Valid v d) : (den (selectedTable v) : ℝ) = 2*d*d := by
  rw [selectedTable,den,h.packed _ _ (by decide) (by decide)]
  change 2*(d:ℝ)*d*(leftSide.eval (fun _ => 1) * rightSide.eval (fun _ => 1)) = _
  simp [Dist.const]

theorem Valid.basicDen (h : Valid v d) : (den (basicTable v) : ℝ) = 2*d*d := by
  rw [basicTable,den,h.packed _ _ (by decide) (by decide)]
  simp [measure,advance,value,Dist.const]

theorem product {S T : Type} (x : Dist S) (y : Dist T) (f : S → ℝ) (g : T → ℝ) :
    x.eval f * y.eval g = x.eval (fun i => y.eval fun j => f i * g j) := by
  simp only [Dist.mul,Dist.scale_right]

theorem Valid.selected (h : Valid v d) : Aligned (selectedTable v) false 0 0 marked := by
  intro i j hi hj a b
  rw [h.selectedDen]
  change (Serial.packed (make v .picked .opened) (0+i) (0+j) a b : ℝ) = _
  rw [h.packed _ _ hi hj]
  simp only [Nat.zero_add,measure,product leftSide rightSide]
  rfl

theorem Valid.residual (h : Valid v d) : Aligned (basicTable v) false 0 0 basic := by
  intro i j hi hj a b
  rw [h.basicDen]
  change (Serial.packed (make v .winner .winner) (0+i) (0+j) a b : ℝ) = _
  rw [h.packed _ _ hi hj]
  simp only [Nat.zero_add,measure,product Boundary.residual Boundary.residual]
  rfl

end
end HeapBounds.Truncation.Concrete.Count.Serial.Plain
