import MSSC.DocketMove

/-! Each collection record stores a packed row, a target address,
a multiplicity and a destination address. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit H W x : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)
    (dest : Part n → Nat) (i : Nat)

theorem records_fit (sep : 135*2^n ≤ x) (last : Addr H W x)
    (width : ∀ p ∈ P.parts, 2*n+2*(p.maps i).bits+7 ≤ W)
    (dst : ∀ p ∈ P.parts, dest p ≤ x)
    (cap : Data W ↑((c^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ a ∈ records P Z dest i, Data W (a : Int) := by
  intro a ha
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨l,_,mem⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · have hi := (index (paired (packWord Z.hk Z.c₀ (P.z p l)) (pack P.C.loc l.1))).isLt
    exact ScoreK.data_le cap (Nat.le_of_lt hi)
  · exact (last.down (j:=134*2^n+l.1.val) (by have := l.1.isLt; omega)).data
  · exact CollectK.weight_width p i l (width p hp)
  · exact (last.down (dst p hp)).data

end MSSC.RAM.Flow.DocketK
