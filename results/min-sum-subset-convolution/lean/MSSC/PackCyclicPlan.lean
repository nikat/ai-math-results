import MSSC.PackBatch

/-! A common normalized plan for any of the three output roles. -/
namespace MSSC.Edition2.CyclicBank
open Kron RAM.Flow.FuseK RAM.Flow.MosaicK

structure Plan (a b c K J digit : Nat) where
  δ : Nat
  T : Tensor3 a b c
  plan : Kron.Plan a b c K
  a₀ : Fin a
  b₀ : Fin b
  c₀ : Fin c
  hk : 0 < K
  one : T a₀ b₀ c₀ = 1
  ok : Tensor.Represents (scale δ T) plan
  budget : 0 < J
  hp : a ≤ J
  hq : b ≤ J
  hs : c ≤ J
  fits : plan.length ≤ J^K
  div : 0 < digit

variable {a b c u v s r K J digit : Nat}

def forCells (e : ScaledEngine u v b c s r K J 0 digit) : Plan (u*v) b c K J digit :=
  ⟨e.δ,e.T.tensor,e.plan,e.a₀,e.b₀,e.c₀,e.hk,e.one,e.ok,e.budget,e.hp,e.hq,e.hs,e.fits,e.div⟩

def Plan.turn (e : Plan a b c K J digit) : Plan b c a K J digit :=
  ⟨e.δ,fun y z x => e.T x y z,Tensor.rotate e.plan,e.b₀,e.c₀,e.a₀,e.hk,e.one,
    Tensor.rotate_correct e.ok,e.budget,e.hq,e.hs,e.hp,by
      rw [Tensor.rotate,List.length_map]
      exact e.fits,e.div⟩

end MSSC.Edition2.CyclicBank
