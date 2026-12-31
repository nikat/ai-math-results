import MSSC.CollectSum
import MSSC.CollectWidth

/-! Any list of open keys can be read as soon as the corresponding
tensor entries are available. Their addresses also bound the row indices. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {n H W b q : Nat} {m : Mem}
    (p : Part n) (β k : Nat) (f g h : Table n) (i V dst : Nat)
    (row : Join.Label n → Nat) (ls : List (Join.Label n))

theorem requests_ready (sub : ls ⊆ p.keys)
    (prepared : AxisK.Prepared β k q f g h p.plan.r m) (hk : k ≤ β)
    (whole : p.plan.Whole p.field) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (dest : Addr H W dst) (lo : 80 ≤ dst) (bank : 135*2^n ≤ b)
    (ptr : ∀ l ∈ ls, Addr H W
      (b+(row l*V+(Cyclic.key pos (AxisK.Z β k f g h p.plan.r l.1)).val)))
    (output : ∀ l ∈ ls, m (b+(row l*V+(Cyclic.key pos (AxisK.Z β k f g h p.plan.r l.1)).val)) =
      DonorK.denseCount p β k f g h i V l) :
    ∀ e ∈ requests p β k f g h i V dst row ls, Ready H W b pos m e := by
  intro e he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  have address := ptr l hl
  have high := Nat.two_pow_pos n
  have small := l.1.isLt
  have dr : Addr H W (row l) :=
    address.down (Nat.le_trans (Nat.le_mul_of_pos_right _ pos) (by omega))
  obtain ⟨word,div,mul⟩ := target_width p l prepared hk pos fits bits
  refine ⟨dr.data,weight_width p i l width,dest,?_,address,lo,?_,?_,
    prepared.vals.target l.1,output l hl,word,div,mul,dense_width p β k f g h i V l whole (sub hl) width⟩
  · exact address.down (j:=134*2^n+l.1.val) (by omega)
  · change 80 ≤ 134*2^n+l.1.val
    omega
  · exact Nat.le_trans (show 80 ≤ b by omega) (Nat.le_add_right b _)

end MSSC.RAM.Flow.CollectK
