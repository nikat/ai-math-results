import MSSC.PackCompactRAM
import MSSC.PackQueryRun

/-! Source arrays, ordering lists and the batch parameters stay
accessible while temporary arrays occupy a disjoint heap interval. -/
namespace MSSC.Edition2
open Dense Block

variable {I J : Type} {S : Scope I} {D : Scope J} {q : J → I}

theorem Poly.grow {k : I → Nat} (h : Poly S.n k) (ctx : Extends S D q) :
    Poly D.n (fun i => k (q i)) := by
  obtain ⟨d,t⟩ := h
  exact ⟨d,fun i => by rw [ctx.size];exact t _⟩

theorem VectorRead.grow {A : Type} [IndexCode A] [Inhabited A] {xs : I → List A}
    (h : VectorRead S xs) (ctx : Extends S D q) :
    VectorRead D (fun i => xs (q i)) := by
  let n := fun i => (xs i).length
  have pick := h.get (View.pick S n) h.length.index
  refine VectorRead.intro (h.length.grow ctx) (h.size.grow ctx) ?_
  intro U F y c j idx cap
  exact pick.useCursor (q:=fun i => q (y i)) (j:=fun i => ⟨j i,cap i⟩) (ctx.trans c.extendsTo) idx

theorem Sort.Records.grow {xs : I → List Nat} (h : Sort.Records S xs)
    (ctx : Extends S D q) : Sort.Records D (fun i => xs (q i)) := by
  let n := fun i => (xs i).length
  have pick := h.get (View.pick S n) h.count.index (fun i => i.2.isLt)
  refine ⟨h.count.grow ctx,?_⟩
  intro U F y c j idx cap
  exact pick.useCursor (q:=fun i => q (y i)) (j:=fun i => ⟨j i,cap i⟩) (ctx.trans c.extendsTo) idx

theorem Dense.Parcel.Source.grow {n : I → Nat} {X : I → Parcel.Feed}
    (h : Parcel.Source S n X) (ctx : Extends S D q) (size : Reads S (fun i => 2^n i)) :
    Parcel.Source D (fun i => n (q i)) (fun i => X (q i)) := by
  have pick := h (View.pick S (fun i => 2^n i)) size.index (fun i => i.2.isLt)
  intro U F y c j idx cap
  exact ⟨pick.1.useCursor (q:=fun i => q (y i)) (j:=fun i => ⟨j i,cap i⟩) (ctx.trans c.extendsTo) idx,
    pick.2.useCursor (q:=fun i => q (y i)) (j:=fun i => ⟨j i,cap i⟩) (ctx.trans c.extendsTo) idx⟩

variable {m d r : Nat} {p : Sheet m d r}

theorem Dense.Pattern.Input.grow {v : I → Pattern p} (h : Pattern.Input S v)
    (ctx : Extends S D q) : Pattern.Input D (fun i => v (q i)) :=
  ⟨h.z.grow ctx,h.i.grow ctx,h.x.grow ctx,h.y.grow ctx,h.d.grow ctx,h.f.grow ctx,
    h.b.grow ctx,h.e.grow ctx,h.t.grow ctx,h.order.grow ctx,h.B.grow ctx,h.T.grow ctx⟩

theorem Dense.Pattern.Input.n {v : I → Pattern p} (h : Pattern.Input S v) :
    Reads S (fun i => (v i).n) := h.order.length.congr (fun i => (v i).perm.length)

theorem Dense.Pattern.Input.masks {v : I → Pattern p} (h : Pattern.Input S v) :
    Reads S (fun i => 2^(v i).n) := (Reads.const _ 2).power h.n h.N

theorem Dense.Parcel.Input.grow {w : I → Parcel p} (h : Parcel.Input S w)
    (ctx : Extends S D q) : Parcel.Input D (fun i => w (q i)) :=
  ⟨h.task.grow ctx,h.j.grow ctx,h.u.grow ctx,h.start.grow ctx⟩

end MSSC.Edition2
