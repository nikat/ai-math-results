import MSSC.PackQueryList

/-! Generate all cell and offset records after compaction. Keys
and weights are read using the full physical mask. -/
namespace MSSC.Edition2.Dense
open Block Masks Sparse Kron Contraction

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Parcel p} {a : I → Back}

namespace Parcel.Ready

theorem queries (h : Ready S w)
    (back : Back.Input S (fun i => (w i).v.n) (fun i => (w i).v.cellCount) a)
    (o : Output) :
    Bundle.Access S (fun i => (w i).v.b) (fun i => ((a i).queries o (w i)).zsAt) := by
  let n := fun i => (w i).nTargets * (a i).count
  let ctx := View.pick S n
  let x := fun i : Cursor n => leftFin i.2
  let k := fun i : Cursor n => rightFin i.2
  let z := fun i : Cursor n => (w i.1).target (x i)
  have count : Reads S n := h.count.mul back.count
  have j : Reads (S.pick n) (fun i => (x i).val) := count.index.div (back.count.view ctx)
  have t : Reads (S.pick n) (fun i => (k i).val) := count.index.mod (back.count.view ctx)
  have fields := (h.view ctx).target (u:=x) j
  obtain ⟨key,weight⟩ := back.feed ctx fields.mask (fun _ => Pattern.third_lt ..)
  have gate := back.gate.useCursor (q:=Sigma.fst (β:=fun i => Fin (n i))) (j:=fun i => (z i).index) ctx.extendsTo fields.index
  have offset := back.offset.useCursor (q:=Sigma.fst (β:=fun i => Fin (n i))) (j:=k) ctx.extendsTo t
  refine ⟨count,⟨fields.letter,fields.suffix,key.add offset,weight.mul gate⟩,?_⟩
  cases o with
  | cell => exact fields.index
  | union => exact fields.mask

theorem length (h : Ready S w) (o : Output) (l : Leg) :
    Reads S (fun i => Back.size o (w i).v l) := by
  cases o <;> cases l <;> first | exact h.input.size | exact h.input.task.masks

end Parcel.Ready
end MSSC.Edition2.Dense
