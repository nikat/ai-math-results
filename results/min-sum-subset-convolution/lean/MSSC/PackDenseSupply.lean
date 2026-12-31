import MSSC.PackParcelData
import MSSC.PackSparseProbe

/-! A concrete task call. The only random access sources are the
weights and keys of the actual input masks. -/
namespace MSSC.Edition2
open Kron MSSC.Edition2.Suffix

variable {I : Type} {S : Scope I}

theorem Sparse.Generator.ofFn {p : Nat} {m k : I → Nat}
    {f : ∀ i, Fin (k i) → Record p (m i)} (n : Reads S k)
    (get : ∀ {U : Type} {D : Scope U} {q : U → I}, View S D q →
      ∀ {j : ∀ i, Fin (k (q i))}, Reads D (fun i => (j i).val) →
        Fields D (fun i => m (q i)) (fun i => f (q i) (j i))) :
    Generator S m (fun i => List.ofFn (f i)) := by
  refine ⟨n.congr (fun _ => List.length_ofFn.symm),?_⟩
  intro U D q ctx j idx
  have r := get ctx (j:=fun i => Fin.cast List.length_ofFn (j i)) idx
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  exact r

namespace Dense.Parcel
open Block Sparse CyclicBank
variable {m d r : Nat} {p : Sheet m d r} (w : Parcel p)

def job (base high : Nat) (X Y : Feed) : Task p.A p.B where
  m := w.v.b
  d := w.v.D
  e := high
  x := base
  y := base+3*w.xLen
  base := base+3*w.xLen+3*w.yLen+7
  A := w.v.X
  B := w.v.Y
  xs := w.xs X
  ys := w.ys Y

theorem x_length (X : Feed) : (w.xs X).length = w.xLen := List.length_ofFn
theorem y_length (Y : Feed) : (w.ys Y).length = w.yLen := List.length_ofFn

theorem job_len (base high : Nat) (X Y : Feed) :
    (w.job base high X Y).D = w.xLen + w.yLen := by
  rw [Task.D,job]
  simp only [w.x_length,w.y_length]

variable {w : I → Parcel p} {high : I → Nat} {X Y : I → Feed}

theorem Input.generatorX (g : Input S w) (feed : Source S (fun i => (w i).v.n) X) :
    Generator S (fun i => (w i).v.b) (fun i => (w i).xs (X i)) :=
  Generator.ofFn (f:=fun i => (w i).left (X i)) g.xLen fun ctx _ h =>
    (g.view ctx).left (feed.view ctx) h

theorem Input.generatorY (g : Input S w) (feed : Source S (fun i => (w i).v.n) Y) :
    Generator S (fun i => (w i).v.b) (fun i => (w i).ys (Y i)) :=
  Generator.ofFn (f:=fun i => (w i).right (Y i)) g.yLen fun ctx _ h =>
    (g.view ctx).right (feed.view ctx) h

theorem Input.supply (g : Input S w) (first : Source S (fun i => (w i).v.n) X)
    (second : Source S (fun i => (w i).v.n) Y)
    (addr : Reads S S.h) (wide : Reads S high) (cap : Poly S.n high) :
    Supply S (fun i => (w i).job (S.h i) (high i) (X i) (Y i)) :=
  let y := addr.add ((Reads.const S 3).mul g.xLen)
  ⟨g.generatorX first,g.generatorY second,g.task.b,g.task.d,wide,
   addr,y,(y.add ((Reads.const S 3).mul g.yLen)).add (.const _ 7),
   (((g.task.D.add cap).add g.task.B).add (Poly.const _ 1)),
   fun _ => layerX _ _,fun _ => layerY _ _⟩

end Dense.Parcel
end MSSC.Edition2
