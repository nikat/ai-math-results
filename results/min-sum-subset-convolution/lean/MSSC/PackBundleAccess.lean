import MSSC.PackBundle

/-! A single access proof serves generation, dualization and output.
The cursor may be bound after the kernel has run. -/
namespace MSSC.Edition2.Dense.Bundle
open Sparse Kron MSSC.Edition2.Suffix

variable {I J : Type} {S : Scope I} {D : Scope J} {m d : I → Nat}
    {a : Nat} {x : ∀ i, Bundle a (m i)} {q : J → I}

structure Access (S : Scope I) (m : I → Nat) (x : ∀ i, Bundle a (m i)) : Prop where
  count : Reads S (fun i => (x i).n)
  fields : Fields (S.pick (fun i => (x i).n)) (fun i => m i.1)
    (fun i => (x i.1).item i.2)
  dest : Reads (S.pick (fun i => (x i).n)) (fun i => (x i.1).dest i.2)

namespace Access
variable (g : Access S m x)
include g

theorem get (e : Extends S D q) {j : ∀ u, Fin (x (q u)).n}
    (idx : Reads D (fun u => (j u).val)) :
    Fields D (fun u => m (q u)) (fun u => (x (q u)).item (j u)) ∧
      Reads D (fun u => (x (q u)).dest (j u)) :=
  ⟨g.fields.useCursor (j:=j) e idx,g.dest.useCursor (j:=j) e idx⟩

theorem extend (e : Extends S D q) :
    Access D (fun u => m (q u)) (fun u => x (q u)) := by
  have c := g.count.grow e
  have h := g.get (e.trans (View.pick D (fun u => (x (q u)).n)).extendsTo) (j:=fun v => v.2) c.index
  exact ⟨c,h.1,h.2⟩

theorem generator :
    Generator S m (fun i => (x i).list) :=
  Generator.ofFn (f:=fun i => (x i).item) g.count fun ctx j h =>
    (g.get ctx.extendsTo (j:=j) h).1

theorem flip (r : Reads S d) (size : Poly S.n d)
    (small : ∀ i, ∀ y ∈ (x i).list, y.2.1 < 2^d i) :
    Access S m (fun i => (x i).flip (d i)) :=
  let ctx := View.pick S (fun i => (x i).n)
  ⟨g.count,g.fields.dual (r.view ctx) (size.view ctx) (fun i =>
    small _ _ (List.mem_ofFn.mpr ⟨i.2,rfl⟩)),g.dest⟩

end Access
end MSSC.Edition2.Dense.Bundle
