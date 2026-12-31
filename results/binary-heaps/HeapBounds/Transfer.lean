import HeapBounds.Model

namespace HeapBounds
open HeapBounds.Tree

/-- Run the two subprograms, then sift the untouched root down. -/
def join (x : ℕ) (p q : Prog) : Prog :=
  p.bind (fun l => q.bind (fun r => merge x l r))

/-- Sifting past a pair of empty children costs no comparisons. -/
theorem merge_cost (x : ℕ) (l r : Tree) (v : ℕ → ℕ) :
    (merge x l r).cost v ≤ 2 * max l.ht r.ht := by
  induction l, r using merge.induct <;> rw [merge] <;>
    simp only [ht,Prog.cost,Prog.cost_bind] <;> (try split_ifs) <;> omega

theorem join_spec {n : ℕ} {l r : Tree} {p q : Prog} (x : ℕ)
    (hp : Good n l p) (hq : Good n r q) :
    Good n (node x l r) (join x p q) ∧
      mean n (join x p q) ≤ mean n p + mean n q + (2 : ℝ) * (max l.ht r.ht : ℕ) := by
  constructor
  · intro σ
    let v := value σ
    obtain ⟨a,b,c,d⟩ := hp σ
    obtain ⟨e,f,g,h⟩ := hq σ
    obtain ⟨s,t,u,_⟩ := merge_spec x _ _ v c g
    have bl : l.keys ⊆ (node x l r).keys := by
      intro i hi
      simp [keys,hi]
    have br : r.keys ⊆ (node x l r).keys := by
      intro i hi
      simp [keys,hi]
    simp only [join, Prog.run_bind]
    refine ⟨s.trans ?_, t.trans ?_, u, ?_⟩
    · simp only [shape, a, e]
    · exact (b.append f).cons _
    · apply Prog.uses_bind
      · exact Prog.uses_mono _ _ _ _ d bl
      · apply Prog.uses_bind
        · exact Prog.uses_mono _ _ _ _ h br
        · apply merge_uses_aux
          · simp [keys]
          · exact b.subset.trans bl
          · exact f.subset.trans br
  · have h : ∀ σ : Ranks n, (join x p q).cost (value σ) ≤
        p.cost (value σ) + q.cost (value σ) + 2 * max l.ht r.ht := by
      intro σ
      obtain ⟨a,_,c,_⟩ := hp σ
      obtain ⟨e,_,g,_⟩ := hq σ
      have k := merge_cost x (p.run (value σ)) (q.run (value σ)) (value σ)
      have hl := congrArg Tree.ht a
      have hr := congrArg Tree.ht e
      simp only [shape_ht] at hl hr
      simp only [join, Prog.cost_bind, hl, hr] at k ⊢
      omega
    simpa using mean_join h

def Budget (n : ℕ) (t : Tree) (b : ℝ) : Prop :=
  ∃ p, Good n t p ∧ mean n p ≤ b

theorem Budget.mono {n t b c} (a : Budget n t b) (h : b ≤ c) : Budget n t c := by
  obtain ⟨p,hp,hb⟩ := a
  exact ⟨p,hp,hb.trans h⟩

theorem Budget.combine {n l r b c d} (x : ℕ) (a : Budget n l b) (e : Budget n r c)
    (h : b+c+2*(max l.ht r.ht : ℕ) ≤ (d:ℝ)) : Budget n (node x l r) d := by
  obtain ⟨p,hp,hb⟩ := a
  obtain ⟨q,hq,hc⟩ := e
  obtain ⟨g,j⟩ := join_spec x hp hq
  exact ⟨_,g,by linarith⟩

theorem fallback (n : ℕ) (t : Tree) : Budget n t (2 * (t.ht : ℝ) * t.keys.length) := by
  induction t with
  | nil =>
    refine ⟨.pure nil, ?_, mean_le (fun _ => ?_)⟩
    · intro σ
      exact ⟨rfl, List.Perm.refl _, trivial, trivial⟩
    · simp [Prog.cost,ht]
  | node x l r a b =>
    apply a.combine x b
    simp only [keys,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    have hl : (l.ht:ℝ) ≤ (node x l r).ht := by exact_mod_cast (show l.ht ≤ _ by simp [ht]; omega)
    have hr : (r.ht:ℝ) ≤ (node x l r).ht := by exact_mod_cast (show r.ht ≤ _ by simp [ht]; omega)
    have hm : ((max l.ht r.ht : ℕ) : ℝ) ≤ (node x l r).ht := by
      exact_mod_cast Nat.le_succ (max l.ht r.ht)
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) l.keys.length),
              mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) r.keys.length)]

/-- A single level k of perfect trees suffices. The slack is measured in
comparisons per tree, not comparisons per key. -/
def Packet (k : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Tree), Perfect k t → Fits n t →
    Budget n t (c * ((t.keys.length:ℝ) + 1) - 2 * (k + 1 : ℝ))

theorem Packet.grow {k : ℕ} {c : ℝ} (base : Packet k c) : Packet (k+1) c := by
  intro n t ht hn
  cases ht with
  | @step i x l r a b =>
    apply (base n l a hn.children.1).combine x (base n r b hn.children.2)
    simp only [keys, a.height,b.height,max_self, List.length_cons,List.length_append]
    push_cast
    linarith

theorem Packet.above {k h : ℕ} {c : ℝ} (base : Packet k c) (hh : k ≤ h) :
    Packet h c := by
  induction hh with
  | refl => exact base
  | step _ ih => exact ih.grow

def boundary (k : ℕ) : ℝ := 2 * (k + 1 : ℝ) * 2^(k+1)

/-- In a complete tree at most one child continues the incomplete spine.
The unused slack of the perfect sibling pays for the parent merge. -/
theorem lift_all {k : ℕ} {c : ℝ} (base : Packet k c) (hc : 0 ≤ c)
    (n : ℕ) {h : ℕ} {t : Tree} (ht : Complete h t) (hn : Fits n t) :
    Budget n t (c * t.keys.length + boundary k) := by
  have small : ∀ {i : ℕ} {a : Tree}, Complete i a → i ≤ k →
      Budget n a (c * a.keys.length + boundary k) := by
    intro i a ha hi
    apply (fallback n a).mono
    apply le_add_of_nonneg_of_le (by positivity)
    unfold boundary
    have hs : (a.ht : ℝ) ≤ (k : ℝ)+1 := by
      exact_mod_cast (ha.size.1.trans (Nat.succ_le_succ hi))
    have hl : a.keys.length ≤ 2^(k+1) := by
      have hpow : (2:ℕ)^(i+1) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have := ha.size.2.2
      omega
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
      (by exact_mod_cast hl) (by positivity) (by positivity)
  induction ht with
  | zero => exact small .zero (Nat.zero_le _)
  | tip => exact small .tip (Nat.zero_le _)
  | @left h x l r hl hr ih =>
    by_cases hh : h < k
    · exact small (.left hl hr) hh
    have a := (base.above (show k ≤ h by omega)) n r hr hn.children.2
    apply (ih hn.children.1).combine x a
    have hd := (Complete.left (x:=x) hl hr).size.1
    have hw : ((max l.ht r.ht : ℕ) : ℝ) ≤ (h:ℝ)+1 := by
      exact_mod_cast Nat.le_of_succ_le_succ hd
    simp only [keys, List.length_cons, List.length_append]
    push_cast at hw ⊢
    linarith
  | @right h x l r hl hr ih =>
    by_cases hh : h < k
    · exact small (.right hl hr) hh
    have a := (base.above (show k ≤ h+1 by omega)) n l hl hn.children.1
    apply a.combine x (ih hn.children.2)
    have hd := (Complete.right (x:=x) hl hr).size.1
    have hw : ((max l.ht r.ht : ℕ) : ℝ) ≤ (h:ℝ)+1 := by
      exact_mod_cast Nat.le_of_succ_le_succ hd
    simp only [keys, List.length_cons, List.length_append]
    push_cast at hw ⊢
    linarith

end HeapBounds
