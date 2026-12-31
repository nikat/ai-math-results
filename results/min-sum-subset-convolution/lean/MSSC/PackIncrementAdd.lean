import MSSC.PackCorrected

/-! Accumulate the correction in place after a complete raw pass.
A single width estimate covers the intermediate destination. -/
namespace MSSC.Edition2
open Dense Dense.Contraction RAM RAM.Flow

variable {I : Type} {S : Scope I} {dest L T U H : I → Nat}
    {f g : I → Nat → Int}

theorem Thin.add (a : Thin S.n f) (b : Thin S.n g) :
    Thin S.n (fun i j => f i j+g i j) := by
  obtain ⟨x,p,hx⟩ := a
  obtain ⟨y,r,hy⟩ := b
  exact ⟨_,(p.add r).add (Poly.const _ 1),fun i j => add_bound (hx i j) (hy i j)⟩

namespace Increment

theorem next {out : I → Mem} (area : Dense.Contraction.Array S dest L H)
    (res : Effect S dest L f out) (bound : Thin S.n f) :
    Dense.Contraction.Array (S.update out) dest L H := by
  let ctx : Borrow S (S.update out) id :=
    ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
      fun i j hj => res.2 _ _ (.inl hj)⟩,fun _ => rfl⟩
  refine ⟨area.start.grow ctx.toExtends,area.output.grow ctx.toExtends,area.len.grow ctx.toExtends,
    area.room,area.reg,fun i j hj =>
      (res.2 i j (.inl (Nat.lt_of_lt_of_le hj (area.reg i)))).trans (area.init i j hj),?_⟩
  obtain ⟨b,p,old⟩ := area.bound
  obtain ⟨w,c,inc⟩ := bound
  refine ⟨_,(p.add c).add (Poly.const _ 1),?_⟩
  intro i j hj
  change (out i (dest i+j)).natAbs ≤ _
  rw [res.1 i j hj]
  exact add_bound (old i j hj) (inc i j)

theorem add (a : Increment S dest L T f) (b : Increment S dest L U g) :
    Increment S dest L (fun i => T i+U i) (fun i j => f i j+g i j) := by
  refine ⟨Thin.add (S:=S) a.width b.width,?_⟩
  intro V D q ctx cap area
  obtain ⟨mid,first,h⟩ := a.run ctx area
  have frame : Borrow D (D.update mid) id :=
    ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
      fun i j hj => h.2 _ _ (.inl hj)⟩,fun _ => rfl⟩
  obtain ⟨out,second,k⟩ := b.run (ctx.trans frame) (next area h (a.width.grow ctx.toExtends))
  refine ⟨out,first.seq second,?_,fun i j hj => (k.2 _ _ hj).trans (h.2 _ _ hj)⟩
  intro i j hj
  exact (k.1 i j hj).trans ((congrArg (·+g (q i) j) (h.1 i j hj)).trans (Int.add_assoc ..))

end Increment

namespace Dense.Dispatch
variable {m d r K J digit : Nat} {p : Block.Sheet m d r}
    {Z : CyclicBank.Plan p.A p.B p.C K J digit} {s : I → Dispatch p} {t : I → Trial}

theorem Input.correct (h : Input S s)
    (data : Trial.Input S (fun i => (s i).v.n) (fun i => (s i).v.cellCount) t)
    (format : p.Format) (sound : ∀ i, (s i).v.Sound)
    (bin : Sparse.Binary Z) (kernel : Z.T = p.L.T.tensor) (o : Output) (l : Leg)
    (space : ∀ i, (s i).Space (FloorFilter.Packed.bits (t i).cs) (t i).cs.length digit J K
      (S.h i) (dest i))
    (refund : Increment S dest (fun i => Back.size o (s i).v l) U
      (fun i => (t i).correction (s i).v o l)) :
    Increment S dest (fun i => Back.size o (s i).v l)
      (fun i => (s i).price (FloorFilter.Packed.bits (t i).cs) (t i).cs.length digit J+U i)
      (fun i => (t i).corrected (s i).v o l) :=
  ((h.increment data format bin kernel o l space).add refund).congr
    (fun i j => (t i).exact (s i).v o l j format (sound i))

end Dense.Dispatch
end MSSC.Edition2
