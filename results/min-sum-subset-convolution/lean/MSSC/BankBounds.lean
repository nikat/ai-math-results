import MSSC.BankState

/-! Register width and address estimates for a saved call. -/
namespace MSSC.RAM.Flow.BankK
open Kron RingK FoldK

variable {H W x V n u : Nat} {m t v : Mem}

variable {L β j E k p q s r M w h : Nat}

theorem size_bits (F : Factor p q s r) (size : n ≤ L) (he : E ≤ L)
    (limit : V ≤ (L+β+2)^j * 2^E) (pos : 0 < V)
    (input : M+w ≤ (L+β+2)^h)
    (bits : (L+β+2)^groupWidthDegree F.widthConstant j u h ≤ W) :
    sizeWidth (boundK L β j u) F.widthConstant n ≤ W := by
  obtain ⟨_,fits⟩ := FoldK.bounds (u:=u) he limit
  have all := Nat.le_trans (HistK.word_bound size fits pos input) bits
  obtain ⟨width,cost⟩ := Nat.max_le.mp (Nat.max_le.mp all).1
  exact Nat.max_le.mpr ⟨(Nat.max_le.mp (Nat.max_le.mp width).1).1,by omega⟩

theorem fit_of_header {a l : Nat} (head : AxisK.Header n β q v)
    (ptr : v 24 = a) (len : v 25 = l) (pow : v 29 = p)
    (room : Addr H W (a+4*l)) (axis : Addr H W (135*2^n))
    (bits : AxisK.digits n β q+4 ≤ W) (order : p+2 ≤ W) : Fit W v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ptr]; exact (room.down (by omega)).data
  · rw [len]; exact (room.down (by omega)).data
  · rw [head.bits]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self _) 2) (by omega)
  · rw [head.x]; exact (axis.down (by have := Nat.two_pow_pos n; omega)).data
  · rw [head.y]; exact (axis.down (by have := Nat.two_pow_pos n; omega)).data
  · rw [head.z]; exact (axis.down (by have := Nat.two_pow_pos n; omega)).data
  · rw [pow]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self _) 2) order

end MSSC.RAM.Flow.BankK
