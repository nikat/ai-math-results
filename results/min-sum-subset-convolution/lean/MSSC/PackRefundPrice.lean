import MSSC.PackDenseFrame

/-! Direct correction counts. For each nonzero address the local
indices run independently in each copy of the split letter. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Covering.Quota Masks

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)
    (w : Binary.Zone) (sum : Binary.Zone → Nat → Nat)

def weightAt (a : Nat) :=
  sum v.z (v.delta a) *
    (List.ofFn (fun j : Fin v.b =>
      sum w (p.shift (Little.addr p.L.t (v.localCode a) j)))).prod

def weight := nsum (fun i => v.weightAt w sum (i+1)) (2^v.t-1)

def leftPrice :=
  v.weight w Join.sumLeft * r^v.b * ways v.D v.Y * ways (v.D-v.Y) v.X * p.cuts^v.b

def rightPrice :=
  v.weight w Join.sumRight * r^v.b * ways v.D v.Y * p.cuts^v.b

def pairPrice :=
  v.weight w Join.sumPairs * r^v.b * ways v.D v.Y * ways (v.D-v.Y) v.X * p.cuts^v.b

def keys := (2^v.t-1)*r^v.b*2^(v.z.n+m*v.b)*ways v.D v.Y*p.cuts^v.b

end MSSC.Edition2.Dense.Pattern
