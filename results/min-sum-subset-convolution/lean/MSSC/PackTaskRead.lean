import MSSC.PackAssignRAM

/-! Input and output fields for the cover generator. These declarations
compose the index programs for the task and the four parts of an order. -/
namespace MSSC.Edition2.Rows
open Covering
variable {I J : Type} {S : Scope I} {V : Scope J} {p : J → I}
    {t a : I → Task} {H : I → Word} {s : I → Nat}

structure TaskRead (S : Scope I) (t : I → Task) : Prop where
  g : VectorRead S (fun i => (t i).g)
  y : VectorRead S (fun i => (t i).y)
  z : VectorRead S (fun i => (t i).z)
  b : Reads S (fun i => (t i).b)
  small : Poly S.n (fun i => (t i).b)

theorem TaskRead.view (r : TaskRead S t) (h : View S V p) :
    TaskRead V (fun i => t (p i)) :=
  ⟨r.g.view h,r.y.view h,r.z.view h,r.b.view h,r.small.view h⟩

theorem TaskRead.fixed (r : FiniteRead S t) : TaskRead S t :=
  ⟨(r.map Task.g).vector,(r.map Task.y).vector,(r.map Task.z).vector,r.select Task.b,
    (r.map Task.b).poly⟩

theorem TaskRead.copies (r : TaskRead S t) (n : Reads S s) (short : Poly S.n s) :
    TaskRead S (fun i => (t i).copies (s i)) :=
  ⟨repeat_readable r.g n short,repeat_readable r.y n short,repeat_readable r.z n short,
    n.mul r.b,short.mul r.small⟩

theorem TaskRead.rest (r : TaskRead S t) (b : TaskRead S a) :
    TaskRead S (fun i => (t i).rest (a i)) :=
  ⟨minus_readable r.g b.g,minus_readable r.y b.y,minus_readable r.z b.z,
    r.b.sub b.b,r.small.le (fun _ => Nat.sub_le ..)⟩

theorem TaskRead.all (r : TaskRead S t) (h : VectorRead S H) :
    VectorRead S (fun i => (t i).all (H i)) :=
  r.g.append (r.y.append (r.z.append (repeat_readable h r.b r.small)))

theorem TaskRead.size (r : TaskRead S t) (h : VectorRead S H) :
    Reads S (fun i => (t i).size (H i)) := (r.all h).length

theorem TaskRead.poly (r : TaskRead S t) (h : VectorRead S H) :
    Poly S.n (fun i => (t i).size (H i)) := (r.all h).size

structure PieceRead (S : Scope I) (p : I → Pieces) : Prop where
  g : VectorRead S (fun i => (p i).g)
  y : VectorRead S (fun i => (p i).y)
  z : VectorRead S (fun i => (p i).z)
  blocks : VectorRead S (fun i => (p i).blocks)

theorem PieceRead.cut {x : I → List Nat} (r : TaskRead S t) (a : VectorRead S x) :
    PieceRead S (fun i => Pieces.cut (t i) (x i)) :=
  let v := a.drop r.g.length
  let w := v.drop r.y.length
  ⟨a.take r.g.length,v.take r.y.length,w.take r.z.length,w.drop r.z.length⟩

theorem PieceRead.join {u v : I → Pieces} (a : PieceRead S u) (b : PieceRead S v) :
    PieceRead S (fun i => (u i).join (v i)) :=
  ⟨a.g.append b.g,a.y.append b.y,a.z.append b.z,a.blocks.append b.blocks⟩

theorem PieceRead.order {u : I → Pieces} (a : PieceRead S u) :
    VectorRead S (fun i => (u i).order) :=
  a.g.append (a.y.append (a.z.append a.blocks))

end MSSC.Edition2.Rows
