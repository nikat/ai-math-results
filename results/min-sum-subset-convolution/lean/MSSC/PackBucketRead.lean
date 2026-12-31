import MSSC.PackBuckets

/-! Query right positions by key from an arbitrary view of the
scope, with no pre-existing table or permutation certificate. -/
namespace MSSC.Edition2.Sort.Buckets
open RAM RAM.Flow

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I}
    {b : I → Buckets} {H : I → Nat}

structure Input (S : Scope I) (b : I → Buckets) : Prop where
  n : Reads S (fun i => (b i).n)
  width : Reads S (fun i => (b i).width)
  small : Poly S.n (fun i => (b i).width)
  key : Reads (S.pick (fun i => (b i).n)) (fun i => (b i.1).key i.2)

def Ready (S : Scope I) (b : I → Buckets) :=
  ∀ {U : Type} {D : Scope U} {q : U → I}, View S D q →
    ∀ {k : U → Nat}, Reads D k →
      Records D (fun i => ((b (q i)).group (k i)).map Fin.val)

namespace Input
variable (h : Input S b)
include h

theorem borrow (ctx : Borrow S D q) : Input D (fun i => b (q i)) :=
  ⟨h.n.grow ctx.toExtends,h.width.grow ctx.toExtends,h.small.grow ctx.toExtends,
    h.key.grow (ctx.pick _).toExtends⟩

theorem payload : Reads S (fun i => (b i).payload) :=
  (Gauss.read_log h.n.significant h.n.bits_poly h.n (fun _ => Significant.bits_lt _)).add
    (.const _ 1)

theorem narrow : Poly S.n (fun i => (b i).payload) := h.n.log_poly.add (.const _ 1)

theorem records : Records S (fun i => (b i).xs) := by
  refine ⟨h.n.congr fun _ => (length _).symm,?_⟩
  intro J F y ctx j idx lt
  have k (i : J) : j i < (b (y i)).n := by rw [← length];exact lt i
  have key := h.key.useCursor (q:=y) (j:=fun i => ⟨_,k i⟩) ctx.extendsTo idx
  have base := ((Reads.const _ 2).power h.payload h.narrow).view ctx
  apply (idx.add (base.mul key)).congr
  intro i
  rw [List.getElem?_eq_getElem (lt i)]
  simp only [xs,List.getElem_ofFn]
  rfl

theorem build (base : Reads S S.h)
    (room : ∀ i, S.h i+2*(b i).n+1 ≤ H i) :
    ∃ mem, Write (S.grow H) mem (fun i => (b i).n) ∧
      (∀ i j, j < S.h i ∨ S.h i+2*(b i).n+1 ≤ j → mem i j = S.data i j) ∧
      Ready ((S.grow H).update mem) b := by
  obtain ⟨ys,mem,cmd,good,frame,get⟩ :=
    prepare_lookup h.records (h.payload.add h.width) (h.narrow.add h.small)
      (fun i => (b i).bound) base (fun i => by rw [length];exact room i)
  simp only [length] at cmd frame
  refine ⟨mem,cmd,frame,?_⟩
  intro J F y ctx k key
  have ext : Extends S F y :=
    ⟨ctx.var,ctx.arg,ctx.size,fun i => by
      rw [ctx.high]
      change S.h (y i) ≤ H (y i)
      have := room (y i)
      omega,
      fun i j hj => (congrFun (ctx.data i) j).trans (frame _ _ (.inl hj))⟩
  have eq : (fun i => lookup (ys (y i)) (k i) (b (y i)).payload) =
      (fun i => ((b (y i)).group (k i)).map Fin.val) :=
    funext fun _ => query _ (good _).1 (good _).2.1 _
  rw [← eq]
  exact get ctx key (h.payload.grow ext) (h.narrow.grow ext)

end Input
end MSSC.Edition2.Sort.Buckets
