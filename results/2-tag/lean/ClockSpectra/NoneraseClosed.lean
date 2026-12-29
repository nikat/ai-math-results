import ClockSpectra.NoneraseOddCases

/-! Effective recognition of every closed irreducible pair at radius two. -/
namespace ClockSpectra.NonErase
open Profile OddPair
variable {P : Rules}

def oddTest (P : Rules) (t : Letter × Letter) : Bool :=
  decide (triple (normalize P t 1) 1 2 ∧ normalize P t 2 = [1])

theorem oddTest_sound {t : Letter × Letter} (h : oddTest P t = true) :
    HasClass P (OddPair.classify (normalize P t)) := by
  apply normalize_back (t := t)
  have hs := of_decide_eq_true h
  exact OddPair.classify_correct ⟨hs.1,hs.2⟩

theorem oddTest_complete {i j : Letter} (hne : i ≠ j)
    (hi : triple (P i) i j) (hj : P j = [i]) :
    ∃ t ∈ axes, oddTest P t = true := by
  let k := transpose j 2 i
  have hk : k ≠ 2 := by
    exact (by decide : ∀ i j : Letter, i ≠ j → transpose j 2 i ≠ 2) i j hne
  have hk' : transpose k 1 2 = 2 := by simp [transpose,Ne.symm hk]
  have hh : transpose k 1 1 = k := (by decide : ∀ l : Letter, transpose l 1 1 = l) k
  have hg : transpose j 2 2 = j := (by decide : ∀ l : Letter, transpose l 2 2 = l) j
  have hm : transpose j 2 j = 2 := by simp [transpose]
  have hr : transpose k 1 (transpose j 2 i) = 1 := by
    change transpose k 1 k = 1
    simp [transpose]
  have hr' : transpose j 2 k = i := involution ..
  refine ⟨(j,k),axes_mem _ _,?_⟩
  rw [oddTest,decide_eq_true_eq]
  rcases hi with e|e|e <;>
    simp [triple,normalize,exchange,hh,hk',hr',hg,e,hj,hm,hr]

def closedCheck (P : Rules) : Option Label :=
  match check P with
  | some c => some c
  | none => match axes.find? (oddTest P) with
    | some t => some (OddPair.classify (normalize P t))
    | none => none

theorem closedCheck_sound {c : Label} (h : closedCheck P = some c) : HasClass P c := by
  unfold closedCheck at h
  split at h
  next l hl => cases h; exact check_sound hl
  next =>
    split at h
    next t ht => cases h; exact oddTest_sound (List.find?_some ht)
    next => contradiction

theorem closedCheck_none (h : closedCheck P = none) :
    check P = none ∧
    ∀ i j, i ≠ j → triple (P i) i j → P j ≠ [i] := by
  unfold closedCheck at h
  split at h
  · contradiction
  next hc =>
    split at h
    · contradiction
    next ho =>
      refine ⟨hc,?_⟩
      intro i j ne hi hj
      obtain ⟨t,ht,he⟩ := oddTest_complete ne hi hj
      exact List.find?_eq_none.mp ho _ ht he


/-- The incidence criterion for a closed, strongly connected, two-letter
component with Perron root two, in either ordering. -/
structure CriticalPair (P : Rules) (i j : Letter) : Prop where
  ne : i ≠ j
  left : ∀ k ∈ P i, k = i ∨ k = j
  right : ∀ k ∈ P j, k = j ∨ k = i
  aa : (P i).count i ≤ 1
  bb : (P j).count j ≤ 1
  ab : 0 < (P i).count j
  ba : 0 < (P j).count i
  critical : (P i).count j * (P j).count i = (2 - (P i).count i)*(2 - (P j).count j)

private theorem options {a b c d : Nat} (ha : a ≤ 1) (hd : d ≤ 1)
    (hb : 0 < b) (hc : 0 < c) (hx : b*c = (2-a)*(2-d)) :
    (a+b=2 ∧ d+c=2) ∨ (b=1 ∧ c=4 ∧ a=d ∧ d=0) ∨ (c=1 ∧ b=4 ∧ a=d ∧ d=0) ∨
    (a=1 ∧ b=2 ∧ c=1 ∧ d=0) ∨ (d=1 ∧ c=2 ∧ b=1 ∧ a=0) := by
  have hs := Nat.le_mul_of_pos_right b hc
  have hb4 : b ≤ 4 := by
    have := Nat.mul_le_mul (show 2-a ≤ 2 by omega) (show 2-d ≤ 2 by omega)
    omega
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
      rcases (show b=1 ∨ b=2 ∨ b=3 ∨ b=4 by omega) with rfl|rfl|rfl|rfl <;> omega

private theorem counts {i j : Letter} {w : W}
    (hne : i ≠ j) (hw : ∀ k ∈ w, k = i ∨ k = j) : w.length = w.count i + w.count j := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have hi := ih (fun t ht => hw t (by simp [ht]))
    rcases hw k (by simp) with rfl|rfl <;> simp [hi,hne,Ne.symm hne] <;> omega

private theorem repeated {i j : Letter} {w : W} {n : Nat}
    (hl : w.length = w.count i + w.count j)
    (hi : w.count i = 0) (hj : w.count j = n) : w = List.replicate n j := by
  apply List.eq_replicate_iff.mpr
  exact ⟨by omega,fun k hk => (List.count_eq_length.mp (show w.count j = w.length by omega) k hk).symm⟩

private theorem sorted3 {i j : Letter} {w : W}
    (hne : i ≠ j) (hw : ∀ k ∈ w, k = i ∨ k = j)
    (hi : w.count i = 1) (hj : w.count j = 2) : triple w i j := by
  have hl : w.length = 3 := by rw [counts hne hw,hi,hj]
  match w with
  | [a,b,c] =>
    have h₁ := hw a (by simp)
    have h₂ := hw b (by simp)
    have h₃ := hw c (by simp)
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl <;>
      simp_all [triple,List.count_cons]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

theorem closedCheck_complete {i j : Letter} (h : CriticalPair P i j) :
    ∃ c, closedCheck P = some c := by
  cases hc : closedCheck P with
  | some c => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨hp,ho⟩ := closedCheck_none hc
    obtain ⟨_,he,hr⟩ := check_none hp
    have hi := counts h.ne h.left
    have hj := counts (Ne.symm h.ne) h.right
    exfalso
    rcases options h.aa h.bb h.ab h.ba h.critical with ha|ha|ha|ha|ha
    · obtain ⟨e,h₁,h₂⟩ := (by decide : ∀ i j : Letter, i ≠ j → ∃ e : Letter, e ≠ i ∧ e ≠ j) i j h.ne
      apply he e
      intro k hk
      have ne := h.ne
      rcases (by decide : ∀ i j k e : Letter, i ≠ j → e ≠ i → e ≠ j → k ≠ e → k=i ∨ k=j)
          i j k e ne h₁ h₂ hk with rfl|rfl
      · exact ⟨by omega,fun hm => (h.left e hm).elim h₁ h₂⟩
      · exact ⟨by omega,fun hm => (h.right e hm).elim h₂ h₁⟩
    · exact hr _ _ h.ne (repeated (n := 1) hi (by omega) ha.1)
        (repeated (n := 4) hj (by omega) ha.2.1)
    · exact hr _ _ (Ne.symm h.ne) (repeated (n := 1) hj (by omega) ha.1)
        (repeated (n := 4) hi (by omega) ha.2.1)
    · exact ho _ _ h.ne (sorted3 h.ne h.left ha.1 ha.2.1)
        (repeated (n := 1) hj (by omega) ha.2.2.1)
    · exact ho _ _ (Ne.symm h.ne) (sorted3 (Ne.symm h.ne) h.right ha.1 ha.2.1)
        (repeated (n := 1) hi (by omega) ha.2.2.1)

end ClockSpectra.NonErase
