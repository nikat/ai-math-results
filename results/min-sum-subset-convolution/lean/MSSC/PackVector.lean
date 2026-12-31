import MSSC.PackFiniteRead

/-! Polynomial-length lists with uniform polynomial-time length and
entry programs. Indexing returns the default value out of bounds.
The list is a specification and need not be materialized on the RAM. -/
namespace MSSC.Edition2

class IndexCode (A : Type) where
  code : A → Nat
  inj : ∀ a b, code a = code b → a=b

open IndexCode

instance : IndexCode Nat := ⟨id,fun _ _ e => e⟩
instance {m : Nat} : IndexCode (Fin m) := ⟨Fin.val,fun _ _ => Fin.ext⟩
instance : IndexCode Bool := ⟨Bool.toNat,fun a b => by cases a <;> cases b <;> decide⟩

variable {A B I J : Type} [IndexCode A] [Inhabited A] [IndexCode B] [Inhabited B]
    {S : Scope I} {D : Scope J} {p : J → I} {k : I → Nat}

structure VectorRead (S : Scope I) (xs : I → List A) : Prop where
  length : Reads S (fun i => (xs i).length)
  size : Poly S.n (fun i => (xs i).length)
  get : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p → ∀ {j : J → Nat},
    Reads D j → Reads D (fun y => code ((xs (p y))[j y]?.getD default))

namespace VectorRead

variable {xs ys : I → List A}

theorem congr (a : VectorRead S xs) (e : ∀ i, xs i = ys i) : VectorRead S ys :=
  (funext e : xs = ys) ▸ a

theorem view (a : VectorRead S xs) (c : View S D p) :
    VectorRead D (fun j => xs (p j)) :=
  ⟨a.length.view c,a.size.view c,fun c' _ h => a.get (c.trans c') h⟩

theorem read (a : VectorRead S xs) (j : Reads S k) :
    Reads S (fun i => code ((xs i)[k i]?.getD default)) :=
  a.get (p:=id) ⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ j

theorem intro (len : Reads S (fun i => (xs i).length))
    (size : Poly S.n (fun i => (xs i).length))
    (get : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p → ∀ {j : J → Nat},
      Reads D j → (∀ y, j y < (xs (p y)).length) →
        Reads D (fun y => code ((xs (p y))[j y]?.getD default))) :
    VectorRead S xs := by
  refine ⟨len,size,?_⟩
  intro J E p h j a
  apply a.on_lt (len.view h)
  · intro K F q u lt
    exact get (h.trans u) (a.view u) lt
  · intro K F q u ge
    exact (Reads.const _ (code (default : A))).congr fun i => by
      rw [List.getElem?_eq_none (ge i)]; rfl

theorem append (a : VectorRead S xs) (b : VectorRead S ys) :
    VectorRead S (fun i => xs i ++ ys i) := by
  refine ⟨(a.length.add b.length).congr (fun _ => List.length_append.symm),
    (a.size.add b.size).le (fun _ => Nat.le_of_eq List.length_append),?_⟩
  intro J E p h j c
  apply (c.ite_lt (a.length.view h) (a.get h c) (b.get h (c.sub (a.length.view h)))).congr
  intro i
  split
  next ht => rw [List.getElem?_append_left ht]
  next ht => rw [List.getElem?_append_right (Nat.le_of_not_gt ht)]

theorem take (a : VectorRead S xs) (n : Reads S k) :
    VectorRead S (fun i => (xs i).take (k i)) := by
  refine ⟨(n.min a.length).congr fun _ => List.length_take.symm,
    a.size.le fun i => by rw [List.length_take]; omega,?_⟩
  intro J E p h j c
  apply (c.ite_lt (n.view h) (a.get h c) (.const _ (code (default : A)))).congr
  intro i
  rw [List.getElem?_take]
  split <;> rfl

theorem drop (a : VectorRead S xs) (n : Reads S k) :
    VectorRead S (fun i => (xs i).drop (k i)) := by
  refine ⟨(a.length.sub n).congr fun _ => List.length_drop.symm,
    a.size.le fun i => by rw [List.length_drop]; omega,?_⟩
  intro J E p h j c
  exact (a.get h ((n.view h).add c)).congr fun _ => by rw [List.getElem?_drop]

theorem range (n : Reads S k) (small : Poly S.n k) :
    VectorRead S (fun i => List.range (k i)) := by
  apply intro (n.congr fun _ => List.length_range.symm)
    (small.le fun _ => Nat.le_of_eq List.length_range)
  intro J E p h j c lt
  exact c.congr fun i => by
    have e := lt i
    rw [List.length_range] at e
    rw [List.getElem?_range e]
    rfl

theorem replicate {v : I → A} (n : Reads S k) (small : Poly S.n k)
    (r : Reads S (fun i => code (v i))) :
    VectorRead S (fun i => List.replicate (k i) (v i)) := by
  apply intro (n.congr fun _ => List.length_replicate.symm)
    (small.le fun _ => Nat.le_of_eq List.length_replicate)
  intro J E p h j c lt
  exact (r.view h).congr fun i => by
    have e := lt i
    rw [List.length_replicate] at e
    rw [List.getElem?_replicate,ite_eq_left e]; rfl

theorem map (a : VectorRead S xs) {f : I → A → B}
    (body : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p → ∀ {k : J → A},
      Reads D (fun j => code (k j)) → (∀ j, k j ∈ xs (p j)) →
      Reads D (fun j => code (f (p j) (k j)))) :
    VectorRead S (fun i => (xs i).map (f i)) := by
  apply intro (a.length.congr fun _ => (List.length_map _).symm)
    (a.size.le fun _ => Nat.le_of_eq (List.length_map _))
  intro J E p h j c lt
  have b (i : J) : j i < (xs (p i)).length := by simpa only [List.length_map] using lt i
  apply (body h (k:=fun i => (xs (p i))[j i]?.getD default)
    (a.get h c) (fun i => Rows.get_mem (b i))).congr
  intro i
  rw [List.getElem?_map,List.getElem?_eq_getElem (b i)]
  rfl

end VectorRead
end MSSC.Edition2
