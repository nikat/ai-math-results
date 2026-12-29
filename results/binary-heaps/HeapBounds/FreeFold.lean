import HeapBounds.SourceDefs

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


def scan (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => scan f i + f i

theorem scan_eq (f : ℕ → ℤ) (n : ℕ) :
    (scan f n:ℝ) = ∑ i ∈ Finset.range n, (f i:ℝ) := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,Finset.sum_range_succ,Int.cast_add,ih]

def fold (s : Source) (f : ℕ → ℕ → ℤ) :=
  scan (fun i => scan (fun j => if keep s i j then f i j else 0) 11) 11

theorem fold_eq (s : Source) (f : ℕ → ℕ → ℤ) :
    (fold s f:ℝ) = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
      if keep s i j then (f i j:ℝ) else 0 := by
  simp only [fold,scan_eq,apply_ite Int.cast,Int.cast_zero]

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free
