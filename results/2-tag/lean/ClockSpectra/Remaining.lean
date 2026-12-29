import ClockSpectra.WeightListBase

/-!
A disconnected graph on three vertices has a singleton source or sink.
Its complementary minor must vanish if there is no double self-copy.
The complementary pair cannot be closed at this stage, so the singleton
is necessarily a sink. Non-erasure then makes it a copying letter.
-/
namespace ClockSpectra.Decision
open Profile
open Prune (entry gap positiveTerm negativeTerms)

variable {P : Rules}

/-- A critical two-letter component feeding a separate copying letter. -/
structure FeedingPair (P : Rules) (i j k : Letter) : Prop where
  ne : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  copy : P k = [k]
  feeds : k ∈ P i ∨ k ∈ P j
  aa : (P i).count i ≤ 1
  bb : (P j).count j ≤ 1
  ab : 0 < (P i).count j
  ba : 0 < (P j).count i
  critical : (P i).count j * (P j).count i = (2 - (P i).count i)*(2 - (P j).count j)

private def Separated (P : Rules) (k : Letter) : Prop :=
  (∀ l, l ≠ k → l ∉ P k) ∨ (∀ l, l ≠ k → k ∉ P l)

private theorem separated (hn : Pump.connected P = false) : ∃ k, Separated P k := by
  apply Classical.byContradiction
  intro h
  have ht : Pump.connected P = true := by
    apply (WeightList.connectivity _).mpr
    intro i j
    by_cases he : i = j
    · exact .inl he
    by_cases hd : j ∈ P i
    · exact .inr (.inl hd)
    have ho : ∃ x, x ≠ i ∧ x ∈ P i := by
      apply Classical.byContradiction
      intro hh
      exact h ⟨i,.inl (fun l hl e => hh ⟨l,hl,e⟩)⟩
    have hi : ∃ y, y ≠ j ∧ j ∈ P y := by
      apply Classical.byContradiction
      intro hh
      exact h ⟨j,.inr (fun l hl e => hh ⟨l,hl,e⟩)⟩
    obtain ⟨x,hx,ex⟩ := ho
    obtain ⟨y,hy,ey⟩ := hi
    have same : ∀ i j x y : Letter, i ≠ j → x ≠ i → x ≠ j → y ≠ i → y ≠ j → x = y :=
      by decide
    have xy := same i j x y he hx (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) hy
    subst y
    exact .inr (.inr ⟨x,ex,ey⟩)
  rw [hn] at ht
  contradiction

private theorem minor_of_separated (h : Residual P) (hp : ∀ i, 0 < gap P i)
    (k : Letter) (hk : Separated P k) :
    ∃ i j : Letter, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      entry P i j * entry P j i = gap P i * gap P j := by
  have e := h.critical
  unfold positiveTerm negativeTerms at e
  have none {i j : Letter} (he : j ∉ P i) : entry P i j = 0 := by
    unfold entry
    exact Nat.eq_zero_of_not_pos (fun hh => he (List.count_pos_iff.mp hh))
  have three : ∀ i : Letter, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases three k with rfl|rfl|rfl
  · refine ⟨1,2,by decide,by decide,by decide,Nat.eq_of_mul_eq_mul_left (hp 0) ?_⟩
    rcases hk with hout|hin
    · simp only [none (hout 1 (by decide)),none (hout 2 (by decide)),Nat.zero_mul,
        Nat.mul_zero,Nat.add_zero] at e
      simpa only [Nat.mul_assoc] using e.symm
    · simp only [none (hin 1 (by decide)),none (hin 2 (by decide)),
        Nat.mul_zero,Nat.add_zero] at e
      simpa only [Nat.mul_assoc] using e.symm
  · refine ⟨0,2,by decide,by decide,by decide,Nat.eq_of_mul_eq_mul_left (hp 1) ?_⟩
    rcases hk with hout|hin
    · simp only [none (hout 0 (by decide)),none (hout 2 (by decide)),Nat.zero_mul,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add] at e
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e.symm
    · simp only [none (hin 0 (by decide)),none (hin 2 (by decide)),Nat.zero_mul,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add] at e
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e.symm
  · refine ⟨0,1,by decide,by decide,by decide,Nat.eq_of_mul_eq_mul_left (hp 2) ?_⟩
    rcases hk with hout|hin
    · simp only [none (hout 0 (by decide)),none (hout 1 (by decide)),Nat.zero_mul,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add] at e
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e.symm
    · simp only [none (hin 0 (by decide)),none (hin 1 (by decide)),Nat.zero_mul,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add] at e
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e.symm

private theorem copy_of_sink {k : Letter} (hne : P k ≠ []) (hc : (P k).count k ≤ 1)
    (hs : ∀ l, l ≠ k → l ∉ P k) : P k = [k] := by
  have all (x : Letter) (hx : x ∈ P k) : x = k := by
    by_cases he : x = k
    · exact he
    · exact False.elim (hs x he hx)
  cases e : P k with
  | nil => contradiction
  | cons i l =>
    rw [e] at all hc
    have hi : i = k := all i (by simp)
    subst i
    cases l with
    | nil => rfl
    | cons j l =>
      have hj : j = k := all j (by simp)
      subst j
      simp at hc

theorem Residual.alternatives (h : Residual P) (hn : Pump.connected P = false) :
    (∃ i, (P i).count i = 2) ∨ ∃ i j k, FeedingPair P i j k := by
  by_cases hd : ∃ i, (P i).count i = 2
  · exact .inl hd
  right
  have bound (i : Letter) : entry P i i ≤ 1 := by
    have he : entry P i i ≠ 2 := fun e => hd ⟨i,e⟩
    have hu := h.proper.1 i
    omega
  have hp (i : Letter) : 0 < gap P i := by unfold gap; have := bound i; omega
  obtain ⟨k,hk⟩ := separated hn
  obtain ⟨i,j,ne,ik,jk,hdet⟩ := minor_of_separated h hp k hk
  have prod : 0 < entry P i j * entry P j i := hdet.symm ▸ Nat.mul_pos (hp i) (hp j)
  have ab : 0 < entry P i j := Nat.pos_of_mul_pos_right prod
  have ba : 0 < entry P j i := Nat.pos_of_mul_pos_left prod
  have cover : ∀ i j k x : Letter, i ≠ j → i ≠ k → j ≠ k → x = i ∨ x = j ∨ x = k :=
    by decide
  have hf : k ∈ P i ∨ k ∈ P j := by
    apply Classical.byContradiction
    intro hf
    apply h.noPair i j
    refine ⟨ne,?_,?_,bound i,bound j,ab,ba,hdet⟩
    · intro x hx
      rcases cover i j k x ne ik jk with e|e|rfl
      · exact .inl e
      · exact .inr e
      · exact False.elim (hf (.inl hx))
    · intro x hx
      rcases cover i j k x ne ik jk with e|e|rfl
      · exact .inr e
      · exact .inl e
      · exact False.elim (hf (.inr hx))
  have copy : P k = [k] := by
    rcases hk with ho|hi
    · exact copy_of_sink (h.nonempty k) (bound k) ho
    · exact False.elim (hf.elim (hi i ik) (hi j jk))
  exact ⟨i,j,k,ne,ik,jk,copy,hf,bound i,bound j,ab,ba,hdet⟩

end ClockSpectra.Decision
