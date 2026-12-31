import MSSC.PackQuery

/-! The same occurrence formula holds separately at every
destination on each of the three legs. -/
namespace MSSC.Edition2.Dense.Queries
open Block MSSC.Edition2.Suffix Contraction Parcel Pack

variable {m d r K J digit : Nat} {p : Sheet m d r} {w : Parcel p}
    (q : Queries w) (X Y : Feed) (e : Nat)
    (Z : CyclicBank.Plan p.A p.B p.C K J digit)

def result (l : Leg) (j : Nat) :=
  accum (List.finRange q.n) fun i =>
    accum (Target.instances w) ((q.get i).contribution (2^e) X Y l j)

def select (j : Nat) : Queries w := ⟨q.n,fun i => (q.get i).select j⟩

theorem total (format : p.Format) :
    probe (2^e) p.L.T.tensor w.v.D (w.xs X) (w.ys Y) q.zsAt.list =
      accum (List.finRange q.n) fun i => accum (Target.instances w)
        ((q.get i).z.amount (2^e) X Y (q.get i).data) := by
  rw [probe,Bundle.list,of_fn,List.map_map]
  apply accum_congr
  intro i _
  exact (q.get i).z.expand _ _ _ _ format

theorem paired (format : p.Format) (ok : Z.T = p.L.T.tensor) (l : Leg) (j : Nat) :
    (q.job X Y e).paired Z l j = q.result X Y e l j := by
  cases l with
  | x =>
    change probe (2^e) Z.T w.v.D ((w.xsAt X).select j).list (w.ys Y) q.zsAt.list = _
    rw [ok,w.xs_mask,q.total _ _ _ format]
    exact accum_congr fun i _ => accum_congr fun _ _ => Query.maskX ..
  | y =>
    change probe (2^e) Z.T w.v.D (w.xs X) ((w.ysAt Y).select j).list q.zsAt.list = _
    rw [ok,w.ys_mask,q.total _ _ _ format]
    exact accum_congr fun i _ => accum_congr fun _ _ => Query.maskY ..
  | z =>
    change probe (2^e) Z.T w.v.D (w.xs X) (w.ys Y) (q.select j).zsAt.list = _
    rw [ok,(q.select j).total _ _ _ format]
    exact accum_congr fun i _ => accum_congr fun _ _ => Query.maskZ ..

end MSSC.Edition2.Dense.Queries
