import MSSC.PackContraction

/-! Every orientation obtains both input programs and its output
generator from the same three access proofs. -/
namespace MSSC.Edition2.Dense.Contraction
open CyclicBank Sparse

variable {a b c K J digit : Nat} {I : Type} {S : Scope I}
    {t : I → Contraction a b c} {base : I → Nat}

structure Input (S : Scope I) (t : I → Contraction a b c) : Prop where
  m : Reads S (fun i => (t i).m)
  d : Reads S (fun i => (t i).d)
  e : Reads S (fun i => (t i).e)
  x : Bundle.Access S (fun i => (t i).m) (fun i => (t i).x)
  y : Bundle.Access S (fun i => (t i).m) (fun i => (t i).y)
  z : Bundle.Access S (fun i => (t i).m) (fun i => (t i).z)
  cap : Poly S.n (fun i => depth ((t i).call 0))

namespace Input
variable (h : Input S t)
include h

theorem supply (addr : Reads S base) :
    Supply S (fun i => (t i).call (base i)) :=
  let y := addr.add ((Reads.const S 3).mul h.x.count)
  ⟨h.x.generator,h.y.generator,h.m,h.d,h.e,addr,y,
    (y.add ((Reads.const S 3).mul h.y.count)).add (.const _ 7),h.cap,
    fun i => (t i).left,fun i => (t i).right⟩

theorem width : Poly S.n (fun i => (t i).d) := (h.supply (.const _ 0)).width

theorem first : Input S (fun i => (t i).first) :=
  ⟨h.m,h.d,h.e,h.y,h.z.flip h.d h.width (fun i _ mem => ((t i).back _ mem).1),
    h.x.flip h.d h.width (fun i _ mem => ((t i).left _ mem).1),h.cap⟩

theorem second : Input S (fun i => (t i).second) :=
  ⟨h.m,h.d,h.e,h.z.flip h.d h.width (fun i _ mem => ((t i).back _ mem).1),h.x,
    h.y.flip h.d h.width (fun i _ mem => ((t i).right _ mem).1),h.cap⟩

theorem peak (addr : Reads S base) (Z : CyclicBank.Plan a b c K J digit) :
    Reads S (fun i => (t i).peak digit J K (base i)) := by
  have r := (h.supply addr).limit Z
  exact (r.add ((Reads.const _ 3).mul h.z.count)).congr fun i => by
    change base i+3*(t i).x.n+3*(t i).y.n+7+footprint digit J K ((t i).call 0)+1+
      3*(t i).z.n = _
    unfold Contraction.peak
    omega

theorem price (J digit : Nat) : Reads S (fun i => (t i).price digit J) :=
  ((((h.supply (.const _ 0)).charged digit J).add h.x.count).add h.y.count).add h.z.count

end Input
end MSSC.Edition2.Dense.Contraction
