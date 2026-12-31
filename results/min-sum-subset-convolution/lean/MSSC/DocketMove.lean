import MSSC.DocketData

/-! Relocating a call changes its seven addresses. All data in the
offset and request streams are invariant under relocation. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)
    (dest : Part n → Nat) (i : Nat)

variable (a b₀ z : Nat)

def move := { P with
  a₁ := a
  b₁ := b₀
  z₁ := z
  startAt := a+2*P.C.parts.heads.length
  a₂ := b₀+2*P.C.parts.tails.length
  b₂ := b₀+2*P.C.parts.tails.length+2
  z₂ := z+3*(P.C.parts.heads.length*P.C.parts.tails.length) }

theorem varying_move :
    varying (move P a b₀ z) Z dest i = varying P Z dest i := rfl

theorem shared_move : shared (move P a b₀ z) Z = shared P Z := rfl

variable (β k : Nat) (f g h : Table n) (V : Nat)

theorem jobs_move : (move P a b₀ z).jobs Z dest β k f g h i V =
    P.jobs Z dest β k f g h i V := rfl

theorem charge_move (j E : Nat) :
    (move P a b₀ z).charge Z j n β E = P.charge Z j n β E := rfl

theorem head_tape {st : Mem} (tape : QuotaK.Tape st a (varying P Z dest i)) :
    QuotaK.Tape st a (SweepK.pairs (P.C.parts.heads.map (P.C.leftOffsets Z.hk Z.a₀))) ∧
    QuotaK.Tape st (a+2*P.C.parts.heads.length) (records P Z dest i) := by
  rwa [varying,ShiftK.tape_append_iff,SweepK.pairs_length,List.length_map] at tape

theorem shared_tape {st : Mem} (tape : QuotaK.Tape st b₀ (shared P Z)) :
    QuotaK.Tape st b₀ (SweepK.pairs (P.C.parts.tails.map (P.C.tailOffsets Z.hk Z.a₀))) ∧
    QuotaK.Tape st (b₀+2*P.C.parts.tails.length) [0,133*2^n] ∧
    QuotaK.Tape st (b₀+2*P.C.parts.tails.length+2)
      (SweepK.pairs (P.C.parts.right.map (rightOffsets Z.hk Z.b₀ P.C.second P.C.loc))) := by
  rw [shared,ShiftK.tape_append_iff,SweepK.pairs_length,List.length_map,
    ShiftK.tape_append_iff] at tape
  exact tape

end MSSC.RAM.Flow.DocketK
