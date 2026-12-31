import MSSC.MosaicBatch
import MSSC.PackMosaic

/-! Bind the plan before the input and the batch layout before
the trial modulus. The price excludes the final read loop. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

structure ScaledEngine (u v b c s r K J w digit : Nat) where
  δ : Nat
  T : LocalTensor (u*v) b c s r
  plan : Plan (u*v) b c K
  a₀ : Fin (u*v)
  b₀ : Fin b
  c₀ : Fin c
  hk : 0 < K
  one : T.tensor a₀ b₀ c₀ = 1
  ok : Tensor.Represents (scale δ T.tensor) plan
  budget : 0 < J
  hp : u*v ≤ J
  hq : b ≤ J
  hs : c ≤ J
  fits : plan.length ≤ J^K
  div : 0 < digit

def ScaledEngine.body (e : ScaledEngine u v b c s r K J w digit) := GridK.scaledCommand e.plan w digit e.δ

namespace Batch
variable (P : Batch n u v b c s w K) (Z : ScaledEngine u v b c s r K J w digit)

def normG (st : Mem) := expand P.C.parts.heads P.C.parts.tails
  (P.C.leftOffsets Z.hk Z.a₀) (P.C.tailOffsets Z.hk Z.a₀) P.a₁ P.b₁ P.z₁ st P.pad₁

def normF (st : Mem) := expand [()] P.C.parts.right (fun _ => (0,133*2^n))
  (rightOffsets Z.hk Z.b₀ P.C.second P.C.loc) P.a₂ P.b₂ P.z₂ st P.pad₂

def normRows (p : Part n) := CollectK.row Z.hk Z.c₀ (P.z p) (fun l => pack P.C.loc l.1)

def normJobs (dest : Part n → Nat) (β k : Nat) (f g h : Table n) (i V : Nat) :=
  allRequests P.parts id dest (P.normRows Z) P.labels β k f g h i V

def normCharge (j L β E : Nat) :=
  let N := P.C.parts.heads.length
  let D := N*P.C.parts.tails.length+P.C.parts.right.length
  16*D+10*(N+1)+40+3*BankK.price Z.plan w digit j J L β P.m E D

theorem normCharge_eq (j L β E : Nat) (st : Mem) :
    P.normCharge Z j L β E = 9+((P.normG Z st).work+((P.normF Z st).work+5))+
      3*BankK.price Z.plan w digit j J L β P.m E
        (P.C.parts.heads.length*P.C.parts.tails.length+P.C.parts.right.length) := by
  simp only [normCharge,GridK.Grid.work,normG,normF,expand,List.length_map,List.length_cons,
    List.length_nil]
  omega

end Batch
end MSSC.RAM.Flow.MosaicK
