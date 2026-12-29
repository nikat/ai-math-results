import ClockSpectra.WeightListBase

/-!
In increasing order, an edge of minimal source weight to a larger
weight spends the entire budget of its row. When all three weights
differ, the middle row then has only two possible Diophantine forms.
-/
namespace ClockSpectra.WeightList
open Profile
variable {P : Rules} {q : Letter → Nat}
theorem three : ∀ i : Letter, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem of_middle {x y a b : Nat}
    (h : a*x + b*y = 2*y) (ha : 0 < a) (hxy : x < y) (hy : y < 2*x) :
    2*y = 3*x := by
  have hp : 0 < a*x := Nat.mul_pos ha (by omega)
  have hb : b < 2 := Nat.lt_of_mul_lt_mul_right (show b*y < 2*y by omega)
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · simp at h
    have h1 : 2 < a := Nat.lt_of_mul_lt_mul_right (show 2*x < a*x by omega)
    have h2 : a < 4 := Nat.lt_of_mul_lt_mul_right (show a*x < 4*x by omega)
    rw [show a = 3 by omega] at h
    omega
  · simp at h
    have h1 : a < 2 := Nat.lt_of_mul_lt_mul_right (show a*x < 2*x by omega)
    rw [show a = 1 by omega,Nat.one_mul] at h
    omega

theorem of_top {x z a b : Nat}
    (h : a*x + b*z = 4*x) (hb : 0 < b) (hx : 2*x < z) :
    z = 3*x ∨ z = 4*x := by
  have h1 : b < 2 := Nat.lt_of_mul_lt_mul_right (show b*z < 2*z by omega)
  rw [show b = 1 by omega,Nat.one_mul] at h
  have h2 : a < 2 := Nat.lt_of_mul_lt_mul_right (show a*x < 2*x by omega)
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> omega

theorem System.jump (h : System P q) (h0 : q 0 ≤ q 1) (h1 : q 1 ≤ q 2)
    {i j : Letter} (hi : q i = q 0) (he : j ∈ P i) (hj : q 0 < q j) :
    q j = 2*q 0 := by
  have lb (w : List Letter) : Prune.mass q w = 0 ∨ q 0 ≤ Prune.mass q w := by
    cases w with
    | nil => exact .inl rfl
    | cons k w =>
      right
      rw [Prune.mass]
      rcases three k with rfl|rfl|rfl <;> omega
  obtain ⟨u,v,hu⟩ := List.append_of_mem he
  have hm := h.eqn i
  rw [hu,Prune.mass_append,Prune.mass] at hm
  have := lb u
  have := lb v
  omega

theorem System.not_uniform (h : System P q) (h0 : q 0 ≤ q 1) (h1 : q 1 ≤ q 2) :
    q 0 < q 2 := by
  apply Nat.lt_of_not_ge
  intro he
  have const (w : List Letter) : Prune.mass q w = w.length * q 0 := by
    induction w with
    | nil => simp [Prune.mass]
    | cons i w ih =>
      rw [Prune.mass,ih,List.length_cons,Nat.succ_mul]
      rcases three i with rfl|rfl|rfl <;> omega
  obtain ⟨i,hi⟩ := h.long
  have hw := h.eqn i
  have heq : q i = q 0 := by
    rcases three i with rfl|rfl|rfl <;> omega
  rw [const,heq] at hw
  exact (Nat.ne_of_gt hi) (Nat.eq_of_mul_eq_mul_right (h.pos 0) hw)

theorem System.middle (h : System P q)
    (h0 : q 0 < q 1) (h1 : q 1 < q 2) (h2 : q 2 = 2*q 0) :
    2*q 1 = 3*q 0 := by
  have hr := h.eqn 1
  rw [Prune.mass_three,h2] at hr
  have ha : 0 < (P 1).count 0 + (P 1).count 2 * 2 := by
    rcases path h.connected (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide) with he|⟨he,_⟩
    · have := List.count_pos_iff.mpr he; omega
    · have := List.count_pos_iff.mpr he; omega
  apply of_middle (b := (P 1).count 1) _ ha h0 (by omega)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem System.top (h : System P q)
    (h0 : q 1 = 2*q 0) (h1 : q 1 < q 2) :
    q 2 = 3*q 0 ∨ q 2 = 4*q 0 := by
  have hr := h.eqn 1
  rw [Prune.mass_three,h0] at hr
  have hb : 0 < (P 1).count 2 := by
    rcases path h.connected (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide) with he|⟨_,he⟩
    · have := Prune.mass_member he q
      rw [h.eqn] at this
      omega
    · exact List.count_pos_iff.mpr he
  apply of_top (a := (P 1).count 0 + (P 1).count 1 * 2) _ hb (by omega)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem System.cases_sorted (h : System P q) (h0 : q 0 ≤ q 1) (h1 : q 1 ≤ q 2) :
    (q 1 = q 0 ∧ q 2 = 2*q 0) ∨ (q 1 = 2*q 0 ∧ q 2 = 2*q 0) ∨
    (q 1 = 2*q 0 ∧ q 2 = 3*q 0) ∨ (q 1 = 2*q 0 ∧ q 2 = 4*q 0) ∨
    (2*q 1 = 3*q 0 ∧ q 2 = 2*q 0) := by
  have hp := h.pos 0
  have hl := h.not_uniform h0 h1
  have first := path h.connected (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide)
  by_cases he : q 1 = q 0
  · left; refine ⟨he,?_⟩
    rcases first with e|⟨_,e⟩
    · exact h.jump h0 h1 rfl e hl
    · exact h.jump h0 h1 he e hl
  have step : q 1 = 2*q 0 ∨ q 2 = 2*q 0 := by
    rcases first with e|⟨e,_⟩
    · exact .inr (h.jump h0 h1 rfl e hl)
    · exact .inl (h.jump h0 h1 rfl e (by omega))
  by_cases ht : q 1 = q 2
  · omega
  rcases step with hfirst|hfirst
  · have := h.top hfirst (by omega)
    omega
  · have := h.middle (by omega) (by omega) hfirst
    omega

end ClockSpectra.WeightList
