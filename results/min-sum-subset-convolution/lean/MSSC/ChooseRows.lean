import MSSC.ChooseMass

/-! Enumerating sublists of a prescribed length and unranking them
directly by the sizes of the two branches of Pascal's recurrence. -/
namespace MSSC.Covering.Quota

variable {α : Type}

def rows : List α → Nat → List (List α)
  | [], 0 => [[]]
  | [], _+1 => []
  | _::_, 0 => [[]]
  | x::xs, h+1 => rows xs (h+1) ++ (rows xs h).map (List.cons x)

theorem rows_length (xs : List α) (h : Nat) :
    (rows xs h).length = ways xs.length h := by
  induction xs generalizing h with
  | nil => cases h <;> rfl
  | cons x xs ih => cases h <;> simp [rows,ways,ih]

theorem mem_rows {xs ys : List α} {h : Nat} :
    ys ∈ rows xs h ↔ ys.Sublist xs ∧ ys.length = h := by
  induction xs generalizing ys h with
  | nil => cases h <;> cases ys <;> simp [rows,List.sublist_nil]
  | cons x xs ih =>
    cases h with
    | zero => cases ys <;> simp [rows]
    | succ h =>
      rw [rows,List.mem_append,List.mem_map,List.sublist_cons_iff]
      constructor
      · rintro (a | ⟨ys',a,rfl⟩)
        · exact ⟨.inl (ih.mp a).1,(ih.mp a).2⟩
        · exact ⟨.inr ⟨ys',rfl,(ih.mp a).1⟩,congrArg Nat.succ (ih.mp a).2⟩
      · rintro ⟨a | ⟨ys',rfl,a⟩,len⟩
        · exact .inl (ih.mpr ⟨a,len⟩)
        · exact .inr ⟨ys',ih.mpr ⟨a,Nat.succ.inj len⟩,rfl⟩

theorem rows_nodup {xs : List α} (nd : xs.Nodup) (h : Nat) : (rows xs h).Nodup := by
  induction xs generalizing h with
  | nil => cases h <;> simp [rows]
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    cases h with
    | zero => simp [rows]
    | succ h =>
      rw [rows,List.nodup_append]
      refine ⟨ih tail _,List.Pairwise.map _ ?_ (ih tail _),?_⟩
      · intro a b ne eq
        exact ne (List.cons.inj eq).2
      · intro a ha b hb eq
        obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hb
        apply absent
        apply (mem_rows.mp ha).1.subset
        rw [eq]
        exact List.mem_cons_self

def select : List α → Nat → Nat → List α
  | [], _, _ => []
  | x::xs, h, q =>
    if q < ways xs.length h then select xs h q
    else x :: select xs (h-1) (q-ways xs.length h)

theorem select_eq_getElem {xs : List α} {h q : Nat} (lt : q < ways xs.length h) :
    select xs h q = (rows xs h)[q]'(by rw [rows_length]; exact lt) := by
  induction xs generalizing h q with
  | nil =>
    cases h with
    | zero =>
      have : q = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      subst q
      rfl
    | succ h => exact False.elim (Nat.not_lt_zero _ lt)
  | cons x xs ih =>
    cases h with
    | zero =>
      have h₀ := ways_nil xs.length
      have : q = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      subst q
      rw [select,ite_eq_left (show 0 < ways xs.length 0 by omega),ih (by omega)]
      cases xs <;> rfl
    | succ h =>
      rw [List.length_cons,ways] at lt
      simp only [select,rows]
      split
      next a =>
        rw [List.getElem_append_left (show q < (rows xs (h+1)).length by
          rw [rows_length]; exact a)]
        exact ih a
      next a =>
        have lo : (rows xs (h+1)).length ≤ q := by rw [rows_length]; omega
        rw [List.getElem_append_right lo,List.getElem_map,← rows_length xs (h+1)]
        congr 1
        exact ih (by rw [rows_length,Nat.add_sub_cancel]; omega)

theorem map_select (xs : List α) (h : Nat) :
    (List.range (ways xs.length h)).map (select xs h) = rows xs h := by
  apply List.ext_getElem (by simp [rows_length])
  intro q _ hq
  rw [List.getElem_map,List.getElem_range]
  exact select_eq_getElem (by rw [rows_length] at hq; exact hq)

end MSSC.Covering.Quota
