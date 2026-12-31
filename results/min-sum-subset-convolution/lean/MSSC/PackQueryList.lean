import MSSC.PackTargetRead

/-! One query per cell and offset. The third-leg destination can
be the cell itself or the corresponding ordinary output mask. -/
namespace MSSC.Edition2.Dense
open Block Parcel Contraction Kron

structure Back where
  Z : Feed
  gate : Nat → Int
  count : Nat
  offset : Fin count → Nat

inductive Output | cell | union deriving DecidableEq

namespace Back
variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p}

def atCell (o : Output) (z : Target w) : Nat :=
  match o with
  | .cell => z.index.val
  | .union => z.T

def query (a : Back) (o : Output) (z : Target w) (k : Fin a.count) : Query w :=
  ⟨z,atCell o z,(a.Z z.T).1+↑(a.offset k),(a.Z z.T).2*a.gate z.index.val⟩

def queries (a : Back) (o : Output) (w : Parcel p) : Queries w :=
  ⟨w.nTargets*a.count,fun u => a.query o (w.target (leftFin u)) (rightFin u)⟩

def size (o : Output) (v : Pattern p) (l : Leg) : Nat :=
  match o,l with
  | .cell,.z => v.cellCount
  | _,_ => 2^v.n

theorem indexed (a : Back) (o : Output) (w : Parcel p) (X Y : Feed) (e : Nat) (l : Leg) :
    ((a.queries o w).job X Y e).indexed l (size o w.v l) := by
  cases o <;> cases l
  · exact (a.queries .cell w).indexedX X Y e
  · exact (a.queries .cell w).indexedY X Y e
  · exact fun i => (w.target (leftFin i)).index.isLt
  · exact (a.queries .union w).indexedX X Y e
  · exact (a.queries .union w).indexedY X Y e
  · exact fun _ => Pattern.third_lt ..

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I}
    {w : I → Parcel p} {a : I → Back} {n cells : I → Nat}

structure Input (S : Scope I) (n cells : I → Nat) (a : I → Back) : Prop where
  feed : Parcel.Source S n (fun i => (a i).Z)
  count : Reads S (fun i => (a i).count)
  gate : Read (S.pick cells) (fun i => (a i.1).gate i.2.val)
  offset : Reads (S.pick (fun i => (a i).count)) (fun i => (a i.1).offset i.2)

namespace Input
variable (h : Input S n cells a)
include h

theorem grow (ctx : Extends S D q) (masks : Reads S (fun i => 2^n i)) :
    Input D (fun i => n (q i)) (fun i => cells (q i)) (fun i => a (q i)) := by
  have c := h.count.grow ctx
  let f := fun i => cells (q i)
  let g := fun i => (a (q i)).count
  let e : Extends (S.pick cells) (D.pick f) (fun i => ⟨q i.1,i.2⟩) :=
    ⟨Option.map ctx.var,by intro i t;cases t with
     | none => rfl
     | some t => exact ctx.arg _ _,fun _ => ctx.size _,fun i => ctx.high i.1,
     fun i j hi => ctx.data i.1 j hi⟩
  exact ⟨Parcel.Source.grow (X:=fun i => (a i).Z) h.feed ctx masks,c,h.gate.grow e,
    h.offset.useCursor (q:=fun i : Cursor g => q i.1) (j:=fun i => i.2)
      (ctx.trans (View.pick D g).extendsTo) c.index⟩

end Input
end Back
end MSSC.Edition2.Dense
