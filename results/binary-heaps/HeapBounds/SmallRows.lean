import HeapBounds.SmallValues

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Partition the scalar replay so each kernel reduction is bounded. -/
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

def chunk (n : ℕ) := ((List.range 20).map (fun j => 20*n+j)).all check

theorem c0 : chunk 0 = true := by decide +kernel
theorem c1 : chunk 1 = true := by decide +kernel
theorem c2 : chunk 2 = true := by decide +kernel
theorem c3 : chunk 3 = true := by decide +kernel
theorem c4 : chunk 4 = true := by decide +kernel
theorem c5 : chunk 5 = true := by decide +kernel
theorem c6 : chunk 6 = true := by decide +kernel
theorem c7 : chunk 7 = true := by decide +kernel
theorem c8 : chunk 8 = true := by decide +kernel
theorem c9 : chunk 9 = true := by decide +kernel
theorem c10 : chunk 10 = true := by decide +kernel
theorem c11 : chunk 11 = true := by decide +kernel

theorem tested (i : ℕ) (h : i < 240) : check i = true := by
  have c (n : ℕ) (hn : n < 12) : chunk n = true := by
    have e : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
  apply List.all_eq_true.mp (c (i/20) (by omega))
  exact List.mem_map.mpr ⟨i%20,List.mem_range.mpr (by omega),by omega⟩

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
