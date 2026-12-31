import MSSC.PackRectangleSum

/-! Execute the search on one Cartesian rectangle. The RAM program
uses no traversal of the Cartesian product. -/
namespace MSSC.Edition2.Dense.Rectangle
open Block Contraction Kron FloorFilter FloorFilter.Packed MSSC.Edition2.Sort

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {v : I → Pattern p} {u : ∀ i, Rectangle (v i)} {t : I → Trial} {e b dest : I → Nat}
    (h : Input S u) (g : Trial.Input S (fun i => (v i).n) (fun i => (v i).cellCount) t)
    (o : Output) (l : Leg) (emit : Bool)
    (P : Reads S e) (E : Poly S.n e) (B : Reads S b)

include h g P E B

theorem Input.matching :
    Matching.Input S (fun i => (u i).matching (t i) o l emit (e i) (b i)) := by
  let ks := fun i => 4^(t i).cs.length
  let xs := fun i => (u i).left*ks i
  let ys := fun i => (u i).right
  have k : Reads S ks := (Reads.const S 4).power g.cs.length g.cs.size
  have x : Reads S xs := h.left.mul k
  refine ⟨x,⟨h.right,P.add (.const _ 1),E.add (.const _ 1),?_⟩,?_,?_⟩
  · have ctx := View.pick S ys
    exact (h.grow ctx.extendsTo).stored (g.grow ctx.extendsTo) emit
      (P.view ctx) (E.view ctx) (B.view ctx) Sigma.snd h.right.index
  · have ctx := View.pick S xs
    exact (h.grow ctx.extendsTo).query (g.grow ctx.extendsTo) (P.view ctx) (E.view ctx)
      (fun j => leftFin j.2) (fun j => rightFin j.2)
      (x.index.div (k.view ctx)) (x.index.mod (k.view ctx))
  · intro J D q ctx j y idx idy
    exact (h.grow ctx).item (g.grow ctx) o l (fun i => leftFin (j i)) y
      (idx.div (k.grow ctx)) idy

theorem Input.program (base : Reads S S.h)
    (room : ∀ i, S.h i+2*(u i).right+1 ≤ dest i) :
    Increment S dest (fun i => if emit then Back.size o (v i) l else 1)
      (fun i => (u i).price (t i) o l emit (e i) (b i))
      (fun i j => (u i).sum (paid (v:=v i) (t i) o l emit (e i) (b i) j)) := by
  have job := (h.matching g o l emit P E B).program (emit:=emit)
    (L:=fun i => if emit then Back.size o (v i) l else 1) base room
      (fun i => bounded_match ..)
  exact job.congr fun i j => answered ..

end MSSC.Edition2.Dense.Rectangle
