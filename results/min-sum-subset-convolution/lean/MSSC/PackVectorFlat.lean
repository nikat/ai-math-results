import MSSC.PackVector

/-! Fixed data and uniform blocks. Reading an element of a concatenated
list requires one quotient and a remainder, with the empty case
handled by the common out-of-bounds guard. -/
namespace MSSC.Edition2
open IndexCode Covering

variable {A B I : Type} [IndexCode A] [Inhabited A] [IndexCode B] [Inhabited B]
    {S : Scope I} {k : I → Nat} {xs : I → List A}

theorem FiniteRead.bound (h : FiniteRead S k) : ∃ m, ∀ i, k i ≤ m := by
  obtain ⟨v,ok⟩ := h.choices
  have le (x : Nat) {a : List Nat} (mem : x ∈ a) : x ≤ a.sum := by
    induction a with
    | nil => contradiction
    | cons y a ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|e
      · omega
      · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)
  exact ⟨v.sum,fun i => le _ (ok i)⟩

theorem FiniteRead.vector (a : FiniteRead S xs) : VectorRead S xs := by
  have len := a.map List.length
  apply VectorRead.intro (a.select List.length) len.poly
  intro J E p h j c lt
  obtain ⟨m,small⟩ := len.bound
  have b := c.finite (fun i => Nat.le_trans (Nat.le_of_lt (lt i)) (small _))
  exact ((a.view h).combine b (fun v k => code (v[k]?.getD default))).select id

namespace VectorRead

theorem fixed (S : Scope I) (xs : List A) : VectorRead S (fun _ => xs) :=
  (FiniteRead.const S xs).vector

theorem readOrder {p : I → List Nat} (indices : VectorRead S p) (a : VectorRead S xs) :
    VectorRead S (fun i => Covering.readOrder (p i) (xs i)) := by
  unfold Covering.readOrder
  apply indices.map
  intro J E q h j c _
  exact a.get h (j:=j) c

omit [IndexCode A] [Inhabited A] [IndexCode B] [Inhabited B] in
theorem flat_length (l : List A) {g : A → List B} {m : Nat}
    (size : ∀ a ∈ l, (g a).length = m) : (l.flatMap g).length = l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,size _ List.mem_cons_self,
      ih (fun x h => size _ (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul,Nat.add_comm]

omit [IndexCode A] [IndexCode B] [Inhabited B] in
theorem flat_get (l : List A) {g : A → List B} {m : Nat}
    (pos : 0 < m) (size : ∀ a ∈ l, (g a).length = m) (j : Nat) :
    (l.flatMap g)[j]? = (if j/m<l.length then (g (l[j/m]?.getD default))[j%m]? else none) := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    have len := size _ List.mem_cons_self
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge j m with small|ge
    · rw [List.getElem?_append_left (by omega),Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small]
      simp
    · rw [List.getElem?_append_right (by omega),len,ih (fun x h => size _ (List.mem_cons_of_mem _ h)),
        Nat.div_eq_sub_div pos ge,Nat.mod_eq_sub_mod ge,List.length_cons,List.getElem?_cons_succ]
      simp

theorem flat (a : VectorRead S xs) {f : I → A → List B}
    (len : Reads S k) (poly : Poly S.n k)
    (size : ∀ i, ∀ y ∈ xs i, (f i y).length = k i)
    (body : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p → ∀ {j : J → A},
      Reads D (fun i => code (j i)) → (∀ i, j i ∈ xs (p i)) →
      VectorRead D (fun i => f (p i) (j i))) :
    VectorRead S (fun i => (xs i).flatMap (f i)) := by
  apply intro ((a.length.mul len).congr fun i => (flat_length _ (size i)).symm)
    ((a.size.mul poly).le fun _ => Nat.le_of_eq (flat_length _ (size _)))
  intro J E p h j c lt
  have bound (i : J) : j i < (xs (p i)).length*k (p i) := by
    rw [← flat_length _ (size _)]
    exact lt i
  have pos (i : J) : 0 < k (p i) := by
    have m := bound i
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at m
    omega
  have good (i : J) := (Nat.div_lt_iff_lt_mul (pos i)).mpr (bound i)
  have piece := body h (j:=fun i => (xs (p i))[j i/k (p i)]?.getD default)
    (a.get h (c.div (len.view h))) (fun i => Rows.get_mem (good i))
  exact (piece.read (c.mod (len.view h))).congr fun i => by
    rw [flat_get _ (pos i) (size (p i)),ite_eq_left (good i)]

end VectorRead
end MSSC.Edition2
