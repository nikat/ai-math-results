import MSSC.Bridge
import MSSC.Decoder

/-! Every cell of a reachable machine state fits its running word width.
This covers old input cells, untouched zero cells, and indirect stores. -/

namespace MSSC.RAM

theorem run_width (p : Program) (s : State) (k : Nat) :
    s.width ≤ (run p s k).width := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (width_mono p _)

private theorem bounded_log {β : Nat} {x : Int}
    (h : -(2^β) < x ∧ x < 2^β) : x.natAbs.log2 ≤ β := by
  have eq : (2 : Int)^β = ↑((2 : Nat)^β) := by simp
  rw [eq] at h
  by_cases z : x.natAbs = 0
  · simp [z]
  have b : 2^x.natAbs.log2 ≤ 2^β := Nat.le_trans (Nat.log2_self_le z) (by omega)
  have r := (Nat.le_log2 (by exact Nat.ne_of_gt (Nat.pow_pos (by decide)) :
    2^β ≠ 0)).mpr b
  rwa [Nat.log2_two_pow] at r

theorem initial_fits {n β : Nat} {f g : Table n} (hf : Bounded β f) (hg : Bounded β g)
    (i : Nat) : FitsData (initial n β f g) ((initial n β f g).mem i) := by
  simp only [FitsData, initial]
  split
  · simp only [Int.natAbs_natCast]
    have := Nat.log2_le_self n
    omega
  split
  · simp only [Int.natAbs_natCast]
    have := Nat.log2_le_self β
    omega
  split
  · rename_i h
    have := bounded_log (hf ⟨i-2,h⟩)
    omega
  split
  · rename_i h
    have := bounded_log (hg ⟨i-2-2^n,h⟩)
    omega
  · simp

theorem execute_fits {s : State} (op : Op) (i : Nat) (h : FitsData s (s.mem i)) :
    FitsData (execute s op) ((execute s op).mem i) := by
  unfold FitsData at h ⊢
  cases op <;> simp only [execute, put, touch] <;> try split
  all_goals omega

theorem run_fits {n β : Nat} {f g : Table n} (hf : Bounded β f) (hg : Bounded β g)
    (p : Program) (k i : Nat) :
    let s := run p (initial n β f g) k
    FitsData s (s.mem i) := by
  induction k with
  | zero => exact initial_fits hf hg i
  | succ k ih =>
    simp only [run, step]
    split
    · exact ih
    · exact execute_fits _ i ih

end MSSC.RAM
