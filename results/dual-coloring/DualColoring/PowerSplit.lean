import DualColoring.PowerGrid

/-!
# Expansion of a product of power sums

A split assigns some edge exponents to the first variable and passes
the others to the remaining variables. Each assigned edge contributes
its entire positive exponent.
-/

namespace DualColoring.Grid
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Circuit

abbrev Split := List Nat × List Nat

def left (a : Nat) (s : Split) : Split := (a :: s.1, s.2)
def right (a : Nat) (s : Split) : Split := (s.1, a :: s.2)

def cuts : List Nat → List Split
  | [] => [([],[])]
  | a :: es => (cuts es).map (left a) ++ (cuts es).map (right a)

theorem cut_perm {es : List Nat} {s : Split} (hs : s ∈ cuts es) :
    (s.1 ++ s.2).Perm es := by
  induction es generalizing s with
  | nil => simp [cuts] at hs; subst s; exact .refl _
  | cons a es ih =>
    rcases List.mem_append.mp hs with h|h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact (ih hr).cons a
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact (List.perm_middle (a := a) (l₁ := r.1) (l₂ := r.2)).trans ((ih hr).cons a)

theorem cut_empty (es : List Nat) :
    ((cuts es).filter fun s => decide (s.1 = [])) = [([],es)] := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [cuts,List.filter_append,List.filter_map,List.filter_map]
    have he : (cuts es).filter ((fun s => decide (s.1 = [])) ∘ left a) = [] := by
      apply List.filter_eq_nil_iff.mpr; simp [left]
    rw [he,List.map_nil,List.nil_append]
    change ((cuts es).filter (fun s => decide (s.1=[]))).map (right a) = _
    rw [ih]; rfl

theorem cut_skip {p : Nat} {es : List Nat} (hp : p ∉ es) :
    ((cuts es).filter fun s => decide (s.1=[p])) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro s hs he
  have eq : s.1 = [p] := of_decide_eq_true he
  exact hp ((cut_perm hs).subset (List.mem_append_left _ (by simp [eq])))

theorem cut_single {es : List Nat} (nd : es.Nodup) (p : Nat) :
    ((cuts es).filter fun s => decide (s.1=[p])) =
      if p ∈ es then [([p],es.erase p)] else [] := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [cuts,List.filter_append,List.filter_map,List.filter_map]
    have er : (cuts es).filter ((fun s => decide (s.1 = [p])) ∘ right a) =
        (cuts es).filter (fun s => decide (s.1 = [p])) := rfl
    rw [er]
    by_cases h : a=p
    · subst a
      have el : (cuts es).filter ((fun s => decide (s.1 = [p])) ∘ left p) =
          (cuts es).filter (fun s => decide (s.1 = [])) := by
        apply List.filter_congr; intro s _; simp [left]
      rw [el,cut_empty,cut_skip ne]
      simp [left]
    · have el : (cuts es).filter ((fun s => decide (s.1 = [p])) ∘ left a) = [] := by
        apply List.filter_eq_nil_iff.mpr; simp [left,h]
      rw [el,ih nd]
      by_cases hm : p ∈ es <;> simp [right,Ne.symm h,hm,List.erase_cons_tail (a:=p) (b:=a) (by simp [h])]

variable {F : Type} [Field F]

def powerSum (xs : List F) (p : Nat) : F := total xs fun x => x^p

def extendKey (j : Nat) (z : List Nat × F) : List Nat × F := (j :: z.1,z.2)

theorem sum_perm {p q : List Nat} (e : p.Perm q) : p.sum = q.sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik

def expand : Nat → List Nat → F → Sparse F
  | 0, [], c => [([],c)]
  | 0, _::_, _ => []
  | n+1, es, c => (cuts es).flatMap fun s =>
      (expand n s.2 c).map (extendKey s.1.sum)

omit [Field F] in
theorem expand_bound (n : Nat) (es : List Nat) (c : F) :
    Bounded (expand n es c) n es.sum := by
  induction n generalizing es with
  | zero => cases es <;> simp [Bounded,expand]
  | succ n ih =>
    intro z hz
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have e := sum_perm (cut_perm hs)
    rw [List.sum_append] at e
    have hb := ih s.2 _ hk
    simp only [extendKey,List.length_cons,List.sum_cons]
    omega

theorem eval_extend (x : F) (xs : List F) (j : Nat) (p : Sparse F) :
    evaluate (p.map (extendKey j)) (x::xs) = x^j * evaluate p xs := by
  rw [evaluate,total_map,evaluate,mul_total]
  apply total_congr
  intro z _
  simp only [extendKey,monomial,mul_assoc]

theorem sum_add {α : Type} (l : List α) (f g : α → F) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => exact (add_zero _).symm
  | cons a l ih => rw [total,total,total,ih]; grind

theorem split_product (x : F) (xs : List F) (es : List Nat) (c : F) :
    total (cuts es) (fun s => x^s.1.sum * (prod (powerSum xs) s.2 * c)) =
      prod (powerSum (x::xs)) es * c := by
  induction es with
  | nil => simp [cuts,total,prod,one_mul,pow_zero,add_zero]
  | cons a es ih =>
    let f := fun s : Split => x^s.1.sum * (prod (powerSum xs) s.2 * c)
    have l (s : Split) : f (left a s) = x^a * f s := by
      simp only [left,f,List.sum_cons,pow_add,mul_assoc]
    have r (s : Split) : f (right a s) = powerSum xs a * f s := by
      simp only [right,f,prod]; grind
    change total (cuts (a::es)) f = _
    rw [cuts,total_append,total_map,total_map]
    simp only [l,r]
    rw [← mul_total, ← mul_total]
    change total (cuts es) f = _ at ih
    rw [ih,prod,show powerSum (x :: xs) a = x^a + powerSum xs a from rfl]
    grind

theorem eval_expand (xs : List F) (es : List Nat) (c : F) :
    evaluate (expand xs.length es c) xs = prod (powerSum xs) es * c := by
  induction xs generalizing es with
  | nil =>
    cases es with
    | nil => simp [evaluate,expand,total,prod,monomial,one_mul,add_zero]
    | cons p es => simp [evaluate,expand,total,prod,powerSum,zero_mul]
  | cons x xs ih =>
    rw [List.length_cons,expand,evaluate,total_flatMap]
    refine Eq.trans ?_ (split_product x xs es c)
    apply total_congr
    intro s _
    exact (eval_extend x xs s.1.sum _).trans (congrArg (x^s.1.sum * ·) (ih s.2))


theorem coeff_extend (p : Sparse F) (j i : Nat) (e : List Nat) :
    coeff (p.map (extendKey j)) (i::e) = if j=i then coeff p e else 0 := by
  rw [coeff,total_map]
  by_cases h : j=i
  · subst j
    simp only [extendKey,List.cons.injEq,true_and,↓reduceIte]
    rfl
  · simp only [extendKey,List.cons.injEq,h,false_and,↓reduceIte]
    induction p with
    | nil => rfl
    | cons a p ih => rw [total,ih,add_zero]

theorem total_support {α : Type} (l : List α) (p : α → Bool) (f : α → F)
    (zero : ∀ a ∈ l, ¬p a → f a = 0) : total l f = total (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,List.filter_cons,ih (fun b hb => zero b (List.mem_cons_of_mem _ hb))]
    split
    · rfl
    next h => rw [zero _ (List.mem_cons_self ..) h,add_comm,add_zero]

theorem coeff_expand (e : List Nat) (pos : ∀ j ∈ e, 0 < j)
    (es : List Nat) (nd : es.Nodup) (len : es.length ≤ e.length) (c : F) :
    coeff (expand e.length es c) e = if es.Perm e then c else 0 := by
  induction e generalizing es with
  | nil =>
    have h : es=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    simp [h,expand,coeff,total,add_zero]
  | cons i e ih =>
    let f := fun s : Split => coeff ((expand e.length s.2 c).map (extendKey s.1.sum)) (i::e)
    have small : ∀ s ∈ cuts es, ¬decide (s.1 = [i]) → f s = 0 := by
      intro s hs hne
      have rem : s.2.Nodup :=
        (List.nodup_append.mp ((cut_perm hs).symm.nodup nd)).2.1
      unfold f
      rw [coeff_extend]
      split
      next eq =>
        have atLeast : 1 < s.1.length := by
          have hi := pos i (List.mem_cons_self ..)
          cases s with
          | mk l r =>
            cases l with
            | nil => simp at eq; omega
            | cons a l =>
              cases l with
              | nil =>
                simp at eq
                simp [eq] at hne
              | cons b l => simp
        have lh := (cut_perm hs).length_eq
        rw [List.length_append] at lh
        rw [List.length_cons] at len
        have lt : s.2.length < e.length := by omega
        rw [ih (fun j hj => pos j (List.mem_cons_of_mem _ hj)) _ rem (Nat.le_of_lt lt)]
        exact ite_eq_right (fun he => (Nat.ne_of_lt lt) he.length_eq)
      · rfl
    rw [List.length_cons,expand,coeff,total_flatMap]
    change total (cuts es) f = _
    rw [total_support (cuts es) _ f small,cut_single nd]
    by_cases hi : i ∈ es
    · rw [ite_eq_left hi,total,total,add_zero]
      unfold f
      have rest : (es.erase i).length ≤ e.length := by
        rw [List.length_erase_of_mem hi]; rw [List.length_cons] at len; omega
      have iff' : es.Perm (i::e) ↔ (es.erase i).Perm e :=
        ⟨fun h => ((List.perm_cons_erase hi).symm.trans h).cons_inv,
          fun h => (List.perm_cons_erase hi).trans (h.cons _)⟩
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero,coeff_extend,↓reduceIte,iff']
      exact ih (fun j hj => pos j (List.mem_cons_of_mem _ hj)) _ (nd.erase _) rest
    · rw [ite_eq_right hi,ite_eq_right (fun h => hi (h.symm.subset (List.mem_cons_self ..)))]
      rfl

end DualColoring.Grid
