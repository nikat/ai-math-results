import MSSC.ChooseInput
import MSSC.ChooseMasks

/-! One coordinate pass writes the free weights and counts two
specified bit sets on the original slice. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

structure StateAt (m : Mem) (a b r x y : Nat) (F C D : Index n) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  two : m 10 = 2
  free : m 4 = F.val
  base : m 5 = C.val
  extra : m 6 = D.val
  dst : m 17 = b
  count : m 18 = x
  check : m 19 = y
  left : m 20 = r
  src : m 21 = a

def Frame (b N : Nat) (m t : Mem) :=
  ∀ j, j < 11 ∨ 21 < j → j < b ∨ b+N ≤ j → t j = m j

theorem Frame.trans {s : Mem} {M : Nat} (h : Frame b N m s) (k : Frame (b+N) M s t) :
    Frame b (N+M) m t := fun j hj away => (k j hj (by omega)).trans (h j hj (by omega))

theorem load_eval (i : Fin n) (src : m 21 = a) (read : m a = ↑(2^i.val : Nat))
    (lo : 80 ≤ a) (last : Addr H W a) (bits : 2*n+7 ≤ W) :
    ∃ s, Eval H W (.op (.load 11 21)) m s 1 ∧ s 11 = ↑(2^i.val : Nat) ∧
      (∀ j, j ≠ 11 → s j = m j) := by
  have data : Data W (↑(2^i.val : Nat)) :=
    Nat.le_trans (Kron.width_of_pow (m:=n)
      (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt i.isLt))) (by omega)
  exact ⟨_,Eval.load (last.down (by omega)) (last.down (by omega)) last data src read,
    write_same ..,fun _ hj => write_other hj _ _⟩

theorem count_step (f : Fin n → Bool) (i : Fin n) (is : List (Fin n)) :
    (i::is).countP f = (f i).toNat + is.countP f := by
  rw [List.countP_cons]
  cases f i <;> simp [Nat.add_comm]

theorem length_step (f : Fin n → Bool) (i : Fin n) (is : List (Fin n)) :
    ((i::is).filter f).length = (f i).toNat + (is.filter f).length := by
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter,count_step]

end MSSC.RAM.Flow.ShapeK
