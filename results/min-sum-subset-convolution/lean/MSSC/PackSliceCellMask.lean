import MSSC.PackJoinBound
import MSSC.PackJoinRead
import MSSC.PackCellCharge

/-! Every pair of rows of the same slice specifies one original cell.
The change is applied to the first mask only after recovering it. -/
namespace MSSC.Edition2.Masks.Join

theorem remainder_apart {n o j : Nat} (h : Apart n o j) :
    Apart n (remainder n o j) j := by
  intro k lt
  have e := h.sum k lt
  rw [remainder,off _ lt]
  have := h k lt
  omega

namespace Slice
variable (s : Slice) (small : s.k < 2^s.n) (dim : s.n = s.i+s.j+s.l)
    (x : Fin s.left) (y : Fin s.right)

def cell : Cell s.n s.i s.j :=
  let a := matched small dim x.isLt y.isLt
  let b := validR small y.isLt
  ⟨s.I x.val y.val,s.J y.val,a.2.1,b.1,a.2.2.1,b.2.2.1,remainder_apart a.1⟩

theorem cell_I : (s.cell small dim x y).I = s.I x.val y.val := rfl
theorem cell_J : (s.cell small dim x y).J = s.J y.val := rfl

theorem cell_O : (s.cell small dim x y).O = s.O x.val := by
  rw [Cell.O,Cell.free,cell_J,cell_I,I,remainder,Suffix.flip,Suffix.flip,
    Nat.xor_assoc (s.O x.val),Nat.xor_comm (s.O x.val),← Nat.xor_assoc,
    Nat.xor_self,Nat.zero_xor]

theorem cell_E :
    (s.cell small dim x y).I ^^^ change s.n s.d (s.cell small dim x y).J = s.E x.val :=
  (matched small dim x.isLt y.isLt).2.2.2.symm

theorem cell_weight :
    ones s.n ((s.cell small dim x y).I ^^^ change s.n s.d (s.cell small dim x y).J) = s.i := by
  rw [cell_E]
  exact (validL small x.isLt).2.2.1

end Slice
end MSSC.Edition2.Masks.Join
