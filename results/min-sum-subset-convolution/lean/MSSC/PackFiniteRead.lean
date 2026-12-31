import MSSC.PackOrderRate
import MSSC.PackAllocation

/-! A fixed finite decision tree is allowed only when its full set
of cases is independent of the input. It need not be regenerated
whenever a constant-size choice of local histogram changes. -/
namespace MSSC.Edition2
variable {I J : Type} {S : Scope I} {D : Scope J} {p : J → I}
    {k u v w : I → Nat}

theorem Reads.ite_lt (a : Reads S k) (b : Reads S u) (yes : Reads S v) (no : Reads S w) :
    Reads S (fun x => if k x < u x then v x else w x) :=
  (b.ite_le a no yes).congr fun _ => by split <;> split <;> omega

theorem Reads.ite_eq (a : Reads S k) (b : Reads S u) (yes : Reads S v) (no : Reads S w) :
    Reads S (fun x => if k x = u x then v x else w x) :=
  (a.ite_le b (b.ite_le a yes no) no).congr fun _ => by split <;> split <;> first | omega | (split <;> omega)

theorem Reads.on_lt (a : Reads S k) (b : Reads S u)
    (yes : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
      (∀ j, k (p j) < u (p j)) → Reads D (fun j => v (p j)))
    (no : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
      (∀ j, u (p j) ≤ k (p j)) → Reads D (fun j => v (p j))) :
    Reads S v := by
  apply (Read.sub b a).test
  · exact yes (.pre S Subtype.val) fun j => by have := j.property; omega
  · exact no (.pre S Subtype.val) fun j => by have := j.property; omega

variable {A B : Type} {f : I → A} {g : I → B}

/-- An explicit finite menu of alternatives and a RAM method for
selecting a case from that menu. -/
structure FiniteRead (S : Scope I) (f : I → A) : Prop where
  choices : ∃ xs : List A, ∀ i, f i ∈ xs
  select : ∀ F : A → Nat, Reads S (fun i => F (f i))

theorem FiniteRead.const (S : Scope I) (v : A) : FiniteRead S (fun _ => v) :=
  ⟨⟨[v],fun _ => List.mem_cons_self⟩,fun _ => .const _ _⟩

theorem FiniteRead.view (a : FiniteRead S f) (c : View S D p) :
    FiniteRead D (fun j => f (p j)) := by
  obtain ⟨xs,mem⟩ := a.choices
  exact ⟨⟨xs,fun _ => mem _⟩,fun F => (a.select F).view c⟩

theorem FiniteRead.map (a : FiniteRead S f) (F : A → B) :
    FiniteRead S (fun x => F (f x)) := by
  obtain ⟨xs,mem⟩ := a.choices
  exact ⟨⟨xs.map F,fun x => List.mem_map.mpr ⟨_,mem x,rfl⟩⟩,fun G => a.select (G ∘ F)⟩

theorem FiniteRead.combine (a : FiniteRead S f) (b : FiniteRead S g)
    {C : Type} (F : A → B → C) : FiniteRead S (fun x => F (f x) (g x)) := by
  obtain ⟨xs,mem⟩ := a.choices
  obtain ⟨ys,bel⟩ := b.choices
  refine ⟨⟨xs.flatMap (fun x => ys.map (F x)),fun x => List.mem_flatMap.mpr
    ⟨_,mem x,List.mem_map.mpr ⟨_,bel x,rfl⟩⟩⟩,?_⟩
  intro G
  classical
  have select (v : List A) : Reads S (fun x => if f x ∈ v then G (F (f x) (g x)) else 0) := by
    induction v with
    | nil => simp only [List.not_mem_nil,↓reduceIte]; exact .const _ _
    | cons z zs ih =>
      apply ((a.select (fun t => if t=z then 1 else 0)).ite_eq (.const _ 1)
        (b.select (fun u => G (F z u))) ih).congr
      intro x
      by_cases h : f x = z <;> simp [h]
  exact (select xs).congr fun x => by simp [mem x]

theorem Reads.finite {m : Nat} (a : Reads S k) (bound : ∀ i, k i ≤ m) : FiniteRead S k := by
  refine ⟨⟨List.range (m+1),fun i => List.mem_range.mpr (Nat.lt_succ_of_le (bound i))⟩,?_⟩
  intro F
  have t (j : Nat) : Reads S (fun i => if k i < j then F (k i) else 0) := by
    induction j with
    | zero => simp only [Nat.not_lt_zero,↓reduceIte]; exact .const _ _
    | succ j ih =>
      apply (a.ite_eq (.const _ j) (.const _ (F j)) ih).congr
      intro i
      by_cases h : k i = j
      · simp [h]
      · rw [ite_eq_right h]; split <;> split <;> omega
  exact (t (m+1)).congr fun x => ite_eq_left (Nat.lt_succ_of_le (bound x))

theorem FiniteRead.poly (h : FiniteRead S k) : Poly S.n k := by
  obtain ⟨xs,mem⟩ := h.choices
  have le (j : Nat) (ys : List Nat) (h : j ∈ ys) : j ≤ ys.sum := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h'
      · omega
      · exact Nat.le_trans (ih h') (Nat.le_add_left _ _)
  exact (Poly.const S.n xs.sum).le fun x => le _ _ (mem x)

end MSSC.Edition2
