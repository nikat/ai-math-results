import MSSC.FlowPair
import MSSC.FlowInitial

/-! Make literal registers available without destroying either input.
The original header is untouched. After processing r pairs, the r odd
registers 3, 5, ... are zero and usable as scratch. -/
namespace MSSC.RAM.Flow.Pack
variable {r j i H W n β : Nat} {f g : Table n}

def slot (j : Nat) := 2+2*j

def save (m : Mem) : Nat → Mem
  | 0 => m
  | r+1 =>
    let i := slot r
    write (write (save m r) i (pair (m i) (m (i+1)))) (i+1) 0

theorem save_outside (m : Mem) (r i : Nat) (hi : i < 2 ∨ slot r ≤ i) :
    save m r i = m i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have step : slot (r+1) = slot r + 2 := by unfold slot; omega
    have low : 2 ≤ slot r := Nat.le_add_right ..
    rw [save,write_other (by omega),write_other (by omega)]
    exact ih (by omega)

theorem save_pair (m : Mem) (hj : j < r) :
    save m r (slot j) = pair (m (slot j)) (m (slot j+1)) ∧ save m r (slot j+1) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [save]
    by_cases eq : j = r
    · subst j
      simp [write]
    · have gap : slot j+1 < slot r := by unfold slot; omega
      simp only [write,show slot j ≠ slot r+1 by omega,show slot j ≠ slot r by omega,
        show slot j+1 ≠ slot r+1 by omega,show slot j+1 ≠ slot r by omega,
        ↓reduceIte]
      exact ih (by omega)

/-- Logical view of the original data. Odd registers in the compressed
range may already contain arbitrary working values. -/
def view (r : Nat) (t : Mem) (i : Nat) : Int :=
  if 2 ≤ i ∧ i < slot r then
    let j := (i-2)/2
    if i = slot j then left (t (slot j)) else right (t (slot j))
  else t i

theorem view_correct {m t : Mem}
    (kept : ∀ j, j < r → t (slot j) = save m r (slot j))
    (outside : ∀ i, i < 2 ∨ slot r ≤ i → t i = m i) : view r t = m := by
  funext i
  rw [view]
  split
  · rename_i hi
    let j := (i-2)/2
    have hj : j < r := by unfold j; unfold slot at hi; omega
    change (if i = slot j then left (t (slot j)) else right (t (slot j))) = m i
    rw [kept j hj,(save_pair m hj).1,left_pair,right_pair]
    split
    · exact congrArg m (by omega)
    · exact congrArg m (by unfold slot j at *; omega)
  · exact outside i (by omega)

theorem view_save (m : Mem) (r : Nat) : view r (save m r) = m :=
  view_correct (fun _ _ => rfl) (save_outside m r)

end MSSC.RAM.Flow.Pack
