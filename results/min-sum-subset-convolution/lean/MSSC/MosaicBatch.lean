import MSSC.MosaicFixed

/-! Bind the plan before the input and the batch layout before
the trial modulus. The price excludes the final read loop. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

structure Engine (u v b c s r K J w digit : Nat) where
  T : LocalTensor (u*v) b c s r
  plan : Plan (u*v) b c K
  a₀ : Fin (u*v)
  b₀ : Fin b
  c₀ : Fin c
  hk : 0 < K
  one : T.tensor a₀ b₀ c₀ = 1
  ok : Tensor.Represents T.tensor plan
  budget : 0 < J
  hp : u*v ≤ J
  hq : b ≤ J
  hs : c ≤ J
  fits : plan.length ≤ J^K
  div : 0 < digit

def Engine.body (e : Engine u v b c s r K J w digit) := GridK.command e.plan w digit

structure Batch (n u v b c s w K : Nat) where
  m : Nat
  t : Nat
  C : Code n t m u v b w (m/K+1)
  slot : Fin m → Fin s → Fin n
  A : Nat
  B : Nat
  parts : List (Part n)
  labels : Part n → List (Join.Label n)
  z : Part n → Join.Label n → Word c m
  startAt : Nat
  a₁ : Nat
  b₁ : Nat
  z₁ : Nat
  a₂ : Nat
  b₂ : Nat
  z₂ : Nat
  pad₁ : Word ((u*v)^K*2^w) (m/K+1)
  pad₂ : Word (b^K*2^w) (m/K+1)

namespace Batch
variable (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)

def G (st : Mem) := expand P.C.parts.heads P.C.parts.tails
  (P.C.leftOffsets Z.hk Z.a₀) (P.C.tailOffsets Z.hk Z.a₀) P.a₁ P.b₁ P.z₁ st P.pad₁

def F (st : Mem) := expand [()] P.C.parts.right (fun _ => (0,133*2^n))
  (rightOffsets Z.hk Z.b₀ P.C.second P.C.loc) P.a₂ P.b₂ P.z₂ st P.pad₂

def rows (p : Part n) := CollectK.row Z.hk Z.c₀ (P.z p) (fun l => pack P.C.loc l.1)

def jobs (dest : Part n → Nat) (β k : Nat) (f g h : Table n) (i V : Nat) :=
  allRequests P.parts id dest (P.rows Z) P.labels β k f g h i V

def charge (j L β E : Nat) :=
  let N := P.C.parts.heads.length
  let D := N*P.C.parts.tails.length+P.C.parts.right.length
  16*D+10*(N+1)+40+BankK.price Z.plan w digit j J L β P.m E D

theorem charge_eq (j L β E : Nat) (st : Mem) :
    P.charge Z j L β E = 9+((P.G Z st).work+((P.F Z st).work+5))+
      BankK.price Z.plan w digit j J L β P.m E
        (P.C.parts.heads.length*P.C.parts.tails.length+P.C.parts.right.length) := by
  simp only [charge,GridK.Grid.work,G,F,expand,List.length_map,List.length_cons,
    List.length_nil]
  omega

end Batch
end MSSC.RAM.Flow.MosaicK
