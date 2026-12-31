import MSSC.PackDenseParcel

/-! Read the actual first, second and cell masks of a task from its
order, layer sizes, address matrix and repeated letters. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Masks Kron Sparse

variable {m d r : Nat} {p : Sheet m d r} {I J : Type} {S : Scope I}
    {T : Scope J} {q : J → I} {v : I → Pattern p}

structure Input (S : Scope I) (v : I → Pattern p) : Prop where
  z : Reads S (fun i => (v i).z.n)
  i : Reads S (fun i => (v i).z.i)
  x : Reads S (fun i => (v i).X)
  y : Reads S (fun i => (v i).Y)
  d : Reads S (fun i => (v i).D)
  f : Reads S (fun i => (v i).f)
  b : Reads S (fun i => (v i).b)
  e : Reads S (fun i => (v i).e)
  t : Reads S (fun i => (v i).t)
  order : VectorRead S (fun i => (v i).perm.slots)
  B : Poly S.n (fun i => (v i).b)
  T : Poly S.n (fun i => (v i).t)

namespace Input
variable (h : Input S v)
include h

theorem view (ctx : View S T q) : Input T (fun i => v (q i)) :=
  ⟨h.z.view ctx,h.i.view ctx,h.x.view ctx,h.y.view ctx,h.d.view ctx,h.f.view ctx,
    h.b.view ctx,h.e.view ctx,h.t.view ctx,h.order.view ctx,h.B.view ctx,h.T.view ctx⟩

theorem N : Poly S.n (fun i => (v i).n) :=
  h.order.size.le fun i => Nat.le_of_eq (v i).perm.length.symm

theorem Z : Poly S.n (fun i => (v i).z.n) := h.N.le fun _ => Nat.le_add_right ..

theorem D : Poly S.n (fun i => (v i).D) := h.N.le fun i => by unfold n;omega

theorem F : Poly S.n (fun i => (v i).f) := h.N.le fun i => by unfold n;omega

theorem W : Poly S.n (fun i => (v i).w) := h.Z.add ((Poly.const _ p.L.t).mul h.B)

theorem width : Reads S (fun i => (v i).w) := h.z.add ((Reads.const S p.L.t).mul h.b)

variable {a j x s u : I → Nat}

theorem action (r : Reads S a) : Reads S (fun i => (v i).action (a i)) :=
  Binary.action h.width h.e r h.t h.W h.T

theorem localCode (r : Reads S a) : Reads S (fun i => (v i).localCode (a i)) :=
  (h.action r).div ((Reads.const S 2).power h.z h.Z)

theorem frame (r : Reads S j) (small : ∀ i, j i < 2^(v i).z.n) :
    Orbit.Input S (fun i => (v i).frame (j i)) :=
  ⟨h.width,h.e,h.t,h.z,r.flip h.z h.Z small,h.W,h.T,h.Z⟩

theorem atMask (r : Reads S a) (b : Reads S j) (t : Reads S u) (w : Reads S x) :
    Reads S (fun i => (v i).atMask (a i) (j i) (u i) (x i)) :=
  read_push (p:=fun i => (v i).perm) h.order (r.add (((Reads.const S 2).power h.z h.Z).mul
    (b.add (((Reads.const S 2).power h.d h.D).mul
      (t.add (((Reads.const S 2).power h.f h.F).mul w))))))

theorem frozen : Reads S (fun i => 2^(v i).f-1) :=
  ((Reads.const S 2).power h.f h.F).sub (.const _ 1)

theorem first {k : ∀ i, p.Entries (v i).b} (e : Reads S a) (b : Reads S u)
    (v' : Letters S (fun i => (v i).b) k) :
    Reads S (fun i => (v i).first (a i) (u i) (k i)) :=
  h.atMask e b h.frozen (p.x_mask v')

theorem second {k : ∀ i, p.Values (v i).b} (e : Reads S a) (b : Reads S u)
    (v' : Letters S (fun i => (v i).b) k) :
    Reads S (fun i => (v i).second (a i) (u i) (k i)) :=
  h.atMask e b (.const _ 0) (p.y_mask v')

theorem third {c : ∀ i, p.Tests (v i).b} (e : Reads S a) (b : Reads S j) (suf : Reads S s)
    (ha : ∀ i, a i < 2^(v i).z.n) (hj : ∀ i, j i < 2^(v i).z.n)
    (v' : Letters S (fun i => (v i).b) c) :
    Reads S (fun i => (v i).third (a i) (j i) (s i) (c i)) :=
  h.atMask (e.xor b h.z h.Z ha hj) suf h.frozen (p.z_mask v')

end Input
end MSSC.Edition2.Dense.Pattern
