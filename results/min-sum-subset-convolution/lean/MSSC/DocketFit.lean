import MSSC.MosaicLinked

/-! The two left offsets sum to an actual packed row, so the
alphabet capacity bounds each offset even if the other list is empty. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit H W x : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)

theorem offset_sum_lt (a : Head n P.t) (E : Index n) :
    (P.C.leftOffsets Z.hk Z.a₀ a).1 + (P.C.tailOffsets Z.hk Z.a₀ E).1 <
      ((u*v)^K*2^w)^(P.m/K+1) := by
  rw [Code.leftOffsets,Code.tailOffsets,←separated Z.hk Z.a₀ P.C.tag P.C.first
    (pack P.C.loc) (fun _ _ => 0) _ _ a E]
  exact Fin.isLt _

theorem left_fit (sep : 135*2^n ≤ x) (last : Addr H W x)
    (cap : Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ a ∈ P.C.parts.heads, Data W ((P.C.leftOffsets Z.hk Z.a₀ a).1 : Int) ∧
      Data W ((P.C.leftOffsets Z.hk Z.a₀ a).2 : Int) := by
  intro a _
  have hi := offset_sum_lt P Z a a.2
  refine ⟨ScoreK.data_le cap (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_lt hi)),?_⟩
  change Data W ↑(132*2^n+a.2.val : Nat)
  exact (last.down (j:=132*2^n+a.2.val) (by have := a.2.isLt; omega)).data

theorem right_fit (n : Nat) (sep : 135*2^n ≤ x) (last : Addr H W x) :
    ∀ _ ∈ [()], Data W (0 : Int) ∧ Data W ↑(133*2^n : Nat) := by
  intro _ _
  exact ⟨(last.down (j:=0) (Nat.zero_le _)).data,(last.down (j:=133*2^n) (by omega)).data⟩

theorem tail_fit (sep : 135*2^n ≤ x) (last : Addr H W x)
    (cap : Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ E ∈ P.C.parts.tails, Data W ((P.C.tailOffsets Z.hk Z.a₀ E).1 : Int) ∧
      Data W ((P.C.tailOffsets Z.hk Z.a₀ E).2 : Int) := by
  intro E _
  have hi := offset_sum_lt P Z (Mask.zeroAddr P.t,E) E
  exact ⟨ScoreK.data_le cap (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_lt hi)),
    (last.down (j:=E.val) (by have := E.isLt; omega)).data⟩

theorem rightOffsets_fit (sep : 135*2^n ≤ x) (last : Addr H W x)
    (cap : Data W ↑((b^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ E ∈ P.C.parts.right, Data W ((rightOffsets Z.hk Z.b₀ P.C.second P.C.loc E).1 : Int) ∧
      Data W ((rightOffsets Z.hk Z.b₀ P.C.second P.C.loc E).2 : Int) := by
  intro E _
  have hi := (index (paired (packWord Z.hk Z.b₀ (P.C.second E)) (pack P.C.loc E))).isLt
  exact ⟨ScoreK.data_le cap (Nat.le_of_lt hi),
    (last.down (j:=E.val) (by have := E.isLt; omega)).data⟩

end MSSC.RAM.Flow.DocketK
