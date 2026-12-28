import DualColoring.Bridge
import DualColoring.Tags

/-!
# Nonvanishing of the Vandermonde product on every summand

The second endpoints of the star tags are precisely the nonroots. Their
distinctness follows from disjointness of the parts. In characteristic two
the pair factors in the Vandermonde product are sums. This module proves
nonvanishing of that product, independently of any determinant formula.
-/

namespace DualColoring.Circuit

theorem nonroots_sublist (p : List (List Nat)) :
    ((tags p).map Prod.snd).Sublist p.flatten := by
  induction p with
  | nil => exact List.Sublist.refl _
  | cons b p ih =>
    cases b with
    | nil => exact ih
    | cons v q =>
      rw [tags, List.map_append, List.map_map, List.flatten_cons]
      have he : q.map (Prod.snd ∘ (v, ·)) = q := List.map_id q
      rw [he]
      exact ((List.Sublist.refl q).append ih).cons v

theorem nonroots_spec {G : Graph} {p : List (List Nat)} {n : Nat} {s : Live}
    (hp : p ∈ parts G.choices n s) :
    ((tags p).map Prod.snd).Nodup ∧
      ∀ i ∈ (tags p).map Prod.snd, i < n ∧ s i = true := by
  have perm := (G.parts_sound hp).1
  have sub := nonroots_sublist p
  exact ⟨(perm.symm.nodup (nd_live n s)).sublist sub,
    fun i hi => mem_live.mp (perm.subset (sub.subset hi))⟩

variable {F : Type}

/-- Each vertex is paired with every later entry of the list exactly once. -/
def vandermondeProduct [OfNat F 1] [Mul F] [Add F] (a : Nat → F) : List Nat → F
  | [] => 1
  | i :: rest =>
    rest.foldr (fun j b => (a i + a j) * b) (vandermondeProduct a rest)

/-- Vandermonde weight on the nonroots of a partition. -/
def vandermonde [OfNat F 1] [Mul F] [Add F] (a : Nat → F)
    (p : List (List Nat)) : F :=
  vandermondeProduct a ((tags p).map Prod.snd)

theorem vandermondeProduct_ne [Zero F] [OfNat F 1] [Mul F] [Add F]
    (a : Nat → F) (one : (1 : F) ≠ 0)
    (mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    {q : List Nat} (pair : q.Pairwise (fun i j => a i + a j ≠ 0)) :
    vandermondeProduct a q ≠ 0 := by
  induction q with
  | nil => exact one
  | cons i q ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pair
    have fold (l : List Nat) (h : ∀ j ∈ l, a i + a j ≠ 0) :
        l.foldr (fun j b => (a i + a j) * b) (vandermondeProduct a q) ≠ 0 := by
      induction l with
      | nil => exact ih tail
      | cons j js hj =>
        rw [List.foldr_cons]
        exact mul _ _ (h j (by simp)) (hj (fun k hk => h k (List.mem_cons_of_mem _ hk)))
    exact fold q head

theorem vandermonde_ne [Zero F] [OfNat F 1] [Mul F] [Add F]
    (a : Nat → F) (one : (1 : F) ≠ 0)
    (mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    {n : Nat} (sep : ∀ i, i < n → ∀ j, j < n → i ≠ j → a i + a j ≠ 0)
    {G : Graph} {p : List (List Nat)}
    (hp : p ∈ parts G.choices n (fun _ => true)) : vandermonde a p ≠ 0 := by
  obtain ⟨nd, mem⟩ := nonroots_spec hp
  apply vandermondeProduct_ne a one mul
  exact nd.imp_of_mem (fun {i j} hi hj ne => sep i (mem i hi).1 j (mem j hj).1 ne)

/-- Distinct field labels on the vertex range suffice in characteristic two. -/
theorem vandermonde_separation [Zero F] [Add F] (a : Nat → F)
    (ct : ∀ x : F, x + x = 0)
    (cancel : ∀ x y z : F, x + z = y + z → x = y)
    {n : Nat} (inj : ∀ i, i < n → ∀ j, j < n → a i = a j → i = j) :
    ∀ i, i < n → ∀ j, j < n → i ≠ j → a i + a j ≠ 0 := by
  intro i hi j hj ne hz
  exact ne (inj i hi j hj (cancel _ _ _ (hz.trans (ct (a j)).symm)))

end DualColoring.Circuit

