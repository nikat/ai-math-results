import MSSC.PackSparseData
import MSSC.PackTurn

/-! RAM interface for a sparse record enumerator. It is independent
of the padding choice and the order of the three roles. -/
namespace MSSC.Edition2.Sparse
open Kron MSSC.Edition2.Suffix

variable {I J : Type} {S : Scope I} {D : Scope J} {p k : Nat}
    {m d : I → Nat} {x : ∀ i, Record p (m i)} {xs : ∀ i, List (Record p (m i))}

structure Fields (S : Scope I) (m : I → Nat) (x : ∀ i, Record p (m i)) : Prop where
  letter : Reads S (fun i => (index (x i).1).val)
  suffix : Reads S (fun i => (x i).2.1)
  key : Read S (fun i => (x i).2.2.1)
  value : Read S (fun i => (x i).2.2.2)

theorem Fields.dual (f : Fields S m x) (r : Reads S d) (size : Poly S.n d)
    (small : ∀ i, (x i).2.1 < 2^d i) :
    Fields S m (fun i => Suffix.dual (d i) (x i)) :=
  ⟨f.letter,f.suffix.xor (((Reads.const _ 2).power r size).sub (.const _ 1)) r size small
    (fun i => by have := Nat.two_pow_pos (d i);omega),f.key.neg,f.value⟩

theorem Fields.triple (f : Fields S m x) (h : 0 < k) (a : Fin p)
    (count : Reads S m) (r : Reads S d) (size : Poly S.n d) :
    Triple S (fun i => point h a (d i) (x i)) :=
  ⟨slot_read (x:=fun i => (x i).1) h a count f.letter,
    Read.add f.suffix (Read.mul ((Reads.const _ 2).power r size) f.key),f.value⟩

structure Generator (S : Scope I) (m : I → Nat)
    (xs : ∀ i, List (Record p (m i))) : Prop where
  count : Reads S (fun i => (xs i).length)
  get : ∀ {J : Type} {D : Scope J} {q : J → I}, View S D q →
    ∀ {j : ∀ i, Fin (xs (q i)).length}, Reads D (fun i => (j i).val) →
      Fields D (fun i => m (q i)) (fun i => (xs (q i)).get (j i))

theorem Generator.dual (g : Generator S m xs) (r : Reads S d) (size : Poly S.n d)
    (small : ∀ i, ∀ x ∈ xs i, x.2.1 < 2^d i) :
    Generator S m (fun i => (xs i).map (Suffix.dual (d i))) := by
  refine ⟨g.count.congr fun _ => Eq.symm (List.length_map _),?_⟩
  intro J E q ctx j a
  let i := fun y => Fin.cast (List.length_map (f:=Suffix.dual (d (q y))) (as:=xs (q y))) (j y)
  have f := g.get ctx (j:=i) a
  have w := f.dual (r.view ctx) (size.view ctx) fun y =>
    small (q y) _ (List.get_mem _ _)
  have eq (y : J) : ((xs (q y)).map (Suffix.dual (d (q y)))).get (j y) =
      Suffix.dual (d (q y)) ((xs (q y)).get (i y)) := by
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  simp only [eq]
  exact w

end MSSC.Edition2.Sparse
