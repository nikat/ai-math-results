import MSSC.PackQuerySum

/-! The actual command for a batch with readable query records.
It accumulates the occurrence sum on any specified free leg. -/
namespace MSSC.Edition2.Dense
open Block Parcel Contraction

variable {m d r K J digit : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Parcel p} {q : ∀ i, Queries (w i)} {X Y : I → Feed} {e : I → Nat}
    {dest L H : I → Nat} {Z : CyclicBank.Plan p.A p.B p.C K J digit}

def identityFeed : Feed := fun i => (↑i,0)

theorem identity_source (S : Scope I) (n : I → Nat) :
    Parcel.Source S n (fun _ => identityFeed) :=
  fun _ _ u _ => ⟨u,.literal _ 0⟩

namespace Parcel.Input
variable (h : Parcel.Input S w)
include h

theorem bundleX (read : Source S (fun i => (w i).v.n) X) :
    Bundle.Access S (fun i => (w i).v.b) (fun i => (w i).xsAt (X i)) :=
  let ctx := View.pick S (fun i => (w i).xLen)
  let v := h.view ctx
  ⟨h.xLen,v.left (s:=fun i => i.2) (read.view ctx) h.xLen.index,
    (v.left (s:=fun i => i.2) (f:=fun _ => identityFeed) (identity_source (S.pick (fun i => (w i).xLen)) (fun i => (w i.1).v.n)) h.xLen.index).key⟩

theorem bundleY (read : Source S (fun i => (w i).v.n) Y) :
    Bundle.Access S (fun i => (w i).v.b) (fun i => (w i).ysAt (Y i)) :=
  let ctx := View.pick S (fun i => (w i).yLen)
  let v := h.view ctx
  ⟨h.yLen,v.right (s:=fun i => i.2) (read.view ctx) h.yLen.index,
    (v.right (s:=fun i => i.2) (f:=fun _ => identityFeed) (identity_source (S.pick (fun i => (w i).yLen)) (fun i => (w i.1).v.n)) h.yLen.index).key⟩

theorem contract (first : Source S (fun i => (w i).v.n) X)
    (second : Source S (fun i => (w i).v.n) Y)
    (qry : Bundle.Access S (fun i => (w i).v.b) (fun i => (q i).zsAt))
    (width : Reads S e) (cap : Poly S.n e) :
    Contraction.Input S (fun i => (q i).job (X i) (Y i) (e i)) :=
  ⟨h.task.b,h.task.d,width,h.bundleX first,h.bundleY second,qry,
   ((h.task.D.add cap).add h.task.B).add (Poly.const _ 1)⟩

theorem collect (first : Source S (fun i => (w i).v.n) X)
    (second : Source S (fun i => (w i).v.n) Y)
    (qry : Bundle.Access S (fun i => (w i).v.b) (fun i => (q i).zsAt))
    (width : Reads S e) (cap : Poly S.n e)
    (format : p.Format) (bin : Sparse.Binary Z) (kernel : Z.T = p.L.T.tensor) (l : Leg)
    (area : Contraction.Array S dest L H)
    (enough : ∀ i, ((q i).job (X i) (Y i) (e i)).peak digit J K (S.h i) ≤ dest i)
    (ok : ∀ i, ((q i).job (X i) (Y i) (e i)).indexed l (L i)) :
    ∃ out, Write (S.grow H) out (fun i => ((q i).job (X i) (Y i) (e i)).price digit J) ∧
      Effect S dest L (fun i => (q i).result (X i) (Y i) (e i) l) out := by
  obtain ⟨out,cmd,eff⟩ := (h.contract first second qry width cap).free bin l area enough ok
  exact ⟨out,cmd,effect_congr eff fun i j => (q i).paired _ _ _ Z format kernel l j⟩

end Parcel.Input
end MSSC.Edition2.Dense
