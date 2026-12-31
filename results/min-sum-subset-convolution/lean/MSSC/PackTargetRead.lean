import MSSC.PackActualTarget

/-! Compute the global destination, full table index and shifted
tensor probe of each cell from its rank in the current batch. -/
namespace MSSC.Edition2.Dense
open Block Masks Sparse Kron Combinations Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Parcel p} {u : ∀ i, (w i).Key}

namespace Parcel.Input
variable (h : Parcel.Input S w)
include h

theorem secondCount : Reads S (fun i => (w i).v.z.j) :=
  (h.j.ones h.task.z h.task.Z).congr fun i => (w i).quota

theorem rankSecond : Reads S (fun i => rank (w i).v.z.n (w i).v.z.j (w i).j) :=
  read_rank h.task.z h.secondCount h.j h.task.Z

theorem outerCount :
    Reads S (fun i => Cell.count (w i).v.z.n (w i).v.z.i (w i).v.z.j) :=
  (read_ways h.task.z h.secondCount h.task.Z).mul
    (read_ways (h.task.z.sub h.secondCount) h.task.i (h.task.Z.le fun _ => Nat.sub_le ..))

theorem unions : Reads S (fun i => (w i).v.unionCount) :=
  read_ways h.task.d (h.task.x.add h.task.y) h.task.D

theorem locals : Reads S (fun i => (w i).v.localCount) :=
  (Reads.const _ _).power h.task.b h.task.B

theorem size : Reads S (fun i => (w i).v.cellCount) := (h.outerCount.mul h.locals).mul h.unions

end Parcel.Input

structure Target.Access (S : Scope I) (w : I → Parcel p) (z : ∀ i, Target (w i)) : Prop where
  index : Reads S (fun i => (z i).index.val)
  mask : Reads S (fun i => (z i).T)
  letter : Reads S (fun i => (Kron.index (z i).test).val)
  suffix : Reads S (fun i => (z i).s)

structure Parcel.Ready (S : Scope I) (w : I → Parcel p) : Prop where
  input : Parcel.Input S w
  records : Sort.Records S (fun i => (w i).kept)

namespace Parcel.Ready
variable (h : Ready S w)
include h

theorem view {U : Type} {D : Scope U} {q : U → I} (ctx : View S D q) :
    Ready D (fun i => w (q i)) :=
  ⟨h.input.view ctx,h.records.view ctx⟩

theorem count : Reads S (fun i => (w i).nTargets) :=
  (h.records.count.mul h.input.locals).mul h.input.unions

theorem readSlot {a : ∀ i, (w i).Position} (idx : Reads S (fun i => (a i).val)) :
    Reads S (fun i => (w i).kept.get (a i)) := by
  have ctx := View.pre S (id : I → I)
  apply (h.records.get ctx idx (fun i => (a i).isLt)).congr
  intro i
  simp

theorem prefixCode {a : ∀ i, (w i).Position} (idx : Reads S (fun i => (a i).val)) :
    Reads S (fun i => ((w i).cell (a i)).code) :=
  (h.input.code (h.readSlot (a:=a) idx) (fun i => ((w i).slot _).1)).congr
    fun i => ((w i).cell_code _).symm

theorem prefixRank {a : ∀ i, (w i).Position} (idx : Reads S (fun i => (a i).val)) :
    Reads S (fun i => ((w i).cell (a i)).index.val) :=
  let free := h.input.task.z.sub h.input.secondCount
  let cap := h.input.task.Z.le (b:=fun i => (w i).v.z.n-(w i).v.z.j) (fun _ => Nat.sub_le ..)
  (h.input.rankSecond.mul (read_ways free h.input.task.i cap)).add
    (read_rank free h.input.task.i (h.prefixCode (a:=a) idx) cap)

theorem target (idx : Reads S (fun i => (u i).val)) :
    Target.Access S w (fun i => (w i).target (u i)) := by
  let a := fun i => (w i).prefixAt (u i)
  let b := fun i => (w i).blockAt (u i)
  let c := fun i => (w i).unionAt (u i)
  have i : Reads S (fun i => (a i).val) := (idx.div h.input.unions).div h.input.locals
  have j : Reads S (fun i => (b i).val) := (idx.div h.input.unions).mod h.input.locals
  have k : Reads S (fun i => (c i).val) := idx.mod h.input.unions
  have dest := (((h.prefixRank (a:=a) i).mul h.input.locals).add j).mul h.input.unions
  have code := h.prefixCode (a:=a) i
  have first : Reads S (fun i => ((w i).cell (a i)).I) :=
    (h.input.task.z.scatter h.input.frame.active code h.input.task.Z).congr
      fun i => ((w i).cell (a i)).restore
  have s := read_unrank h.input.task.d (h.input.task.x.add h.input.task.y) k
    h.input.task.D (fun i => (c i).isLt)
  have v := Letters.of_code (v:=b) h.input.task.b h.input.task.B j
  have t := h.input.task.third first h.input.j s (fun i => ((w i).cell _).wI)
    (fun i => (w i).size) v
  have row := h.input.row (k:=fun i => (w i).localLine (a i))
    ((h.readSlot (a:=a) i).div h.input.columns)
  have g := h.input.frame.address (h.input.frame.key code (fun i => by
    rw [(w i).cell_code]
    exact (w i).code_lt ((w i).slot _).1))
  refine ⟨(dest.add k).congr ?_,t,(p.z_letters row (h.input.task.localCode g) v).index_read,s⟩
  intro x
  rw [(w x).target_index]
  rfl

end Parcel.Ready
end MSSC.Edition2.Dense
