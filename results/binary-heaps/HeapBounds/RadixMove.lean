import HeapBounds.RadixRows

/-! Reading one letter preserves the complete weighted state table.
The divisions occur separately for each incoming direction. -/
namespace HeapBounds.Truncation.Routing.Fast
open Fast.Tree Sparse

@[simp] theorem pos_zero (j : State) (p : Word) : hist j (position p 0 0) = 0 := by
  simp [position,hist]

theorem hist_leaf (j : State) (p : Word) (x y : ℕ) :
    hist j (states p (leaf x y)) = hist j (position p x y) := by
  by_cases e : x+y = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e
    simp [leaf,states,flatten]
  · have h : Nat.beq (x+y) 0 = false := Bool.eq_false_iff.mpr (fun he => e (Nat.beq_eq.mp he))
    simp [leaf,h,states,flatten]

theorem pos_plus (j : State) (p : Word) (a b c d : ℕ) :
    hist j (position p (a+c) (b+d)) =
      hist j (position p a b) + hist j (position p c d) := by
  simp only [hist,position,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  split_ifs <;> omega

theorem step_root (j : State) (p : Word) (m a b : ℕ) (hi : Bool) :
    hist j ((position p a b).flatMap (stepN m hi)) =
      hist j (position p (hold m hi a + draw m hi a) (draw m hi a)) +
      (hist j (position (p++[false]) (draw m hi b) (draw m hi b)) +
       hist j (position (p++[true]) 0 (hold m hi b))) := by
  rw [show position p a b = [((false,p),a), ((true,p),b)] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hist_join,stepN,hist_keep]
  cases hi <;> simp [position,hist,emit,hold,draw,add_comm,add_left_comm,add_assoc]
  by_cases test : (false,p) = j <;> simp [test,add_assoc]

theorem move_hist (j : State) (m : ℕ) (hi : Bool) (t : Tree) (p : Word) (x y : ℕ) :
    hist j (states p (move m hi x y t)) =
      hist j (position p x y) + hist j ((states p t).flatMap (stepN m hi)) := by
  induction t generalizing p x y with
  | nil => rw [move,hist_leaf]; simp [states,flatten]
  | node a b l r il ir =>
    simp only [move, states, flatten, List.flatMap_append, hist_join] at *
    rw [il,ir,step_root,pos_plus]
    ac_rfl

theorem step_drop (m : ℕ) (hi : Bool) (t : Sparse.Rows State) :
    (Sparse.keep t).flatMap (stepN m hi) = t.flatMap (stepN m hi) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨s,a⟩
    by_cases ha : a = 0
    · subst a
      cases hi <;> simp [Sparse.keep,stepN] at ih ⊢ <;> exact ih
    · simp [Sparse.keep,ha] at ih ⊢
      rw [ih]

theorem step_perm (m : ℕ) (hi : Bool) (t : Tree) :
    (packed ((Sparse.keep (states [] t)).flatMap (stepN m hi))).Perm
      (Sparse.keep (states [] (move m hi 0 0 t))) := by
  apply pack _ _ (unique_states _ _)
  intro j
  rw [step_drop,move_hist,pos_zero,zero_add]

theorem walk_perm (m : ℕ) (w : Word) {a : Sparse.Rows State} {t : Tree}
    (h : a.Perm (Sparse.keep (states [] t))) :
    (readN m w a).Perm (Sparse.keep (states [] (walk m w t))) := by
  induction w generalizing a t with
  | nil => exact h
  | cons b w ih =>
    rw [readN,walk]
    exact ih ((pack_perm (h.flatMap_right (stepN m b))).trans (step_perm _ _ _))


end HeapBounds.Truncation.Routing.Fast

#print axioms HeapBounds.Truncation.Routing.Fast.walk_perm
