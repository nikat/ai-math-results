import ClockSpectra.SingletonCoverBase

/-! Two critical singletons and parents of a single critical letter. -/
namespace ClockSpectra.Decision.SingletonCover
open Profile
variable {P : Rules} {i j k : Letter}

theorem Context.no_return (h : Context P) (ne : i ≠ k) (hi : (P i).count i=2)
    (hk : k ∈ P i) : i ∉ P k := by
  intro he
  have hu := h.proper.2 _ _ ne
  simp only [Prune.gap,Prune.entry,hi,Nat.sub_self,Nat.zero_mul] at hu
  have ha := List.count_pos_iff.mpr hk
  have hb := List.count_pos_iff.mpr he
  exact (Nat.not_le_of_gt (Nat.mul_pos ha hb)) hu

theorem Context.no_triangle (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hk : k ∈ P i) (hj : i ∈ P j) : j ∉ P k := by
  intro he
  have hz : Prune.positiveTerm P=0 := by
    have hg : Prune.gap P i=0 := by simp [Prune.gap,Prune.entry,hi]
    rcases (by decide : ∀ x : Letter, x=0 ∨ x=1 ∨ x=2) i with rfl|rfl|rfl <;>
      simp [Prune.positiveTerm,hg]
  rw [h.critical,Prune.negativeTerms] at hz
  have hz₁ : Prune.entry P 0 1*Prune.entry P 1 2*Prune.entry P 2 0=0 := by omega
  have hz₂ : Prune.entry P 0 2*Prune.entry P 2 1*Prune.entry P 1 0=0 := by omega
  have hp : 0 < Prune.entry P i k*Prune.entry P k j*Prune.entry P j i :=
    Nat.mul_pos (Nat.mul_pos (List.count_pos_iff.mpr hk)
      (List.count_pos_iff.mpr he)) (List.count_pos_iff.mpr hj)
  have all : ∀ a b c : Letter, a ≠ b → a ≠ c → b ≠ c →
      (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨
      (a=1 ∧ b=0 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨
      (a=2 ∧ b=0 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) := by decide
  rcases all i j k t.ij t.ik t.jk with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [Nat.mul_eq_zero] at hz₁ hz₂ <;> grind

theorem Context.terminal (h : Context P) (t : Triple i j k)
    (ha : i ∉ P k) (hb : j ∉ P k) : P k=[k] := by
  have hw := all_eq (P k) k (by
    intro x hx
    rcases t.cover x with rfl|rfl|rfl
    · contradiction
    · contradiction
    · rfl)
  have hc : (P k).count k ≤ 2 := h.proper.1 _
  rcases (show (P k).count k=0 ∨ (P k).count k=1 ∨ (P k).count k=2 by omega)
    with he|he|he <;> rw [he] at hw
  · exact False.elim (h.nonempty k hw)
  · exact hw
  · exact False.elim (h.noDoubling k hw)

theorem Context.parallel (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hj : (P j).count j=2) : k ∈ P j := by
  obtain ⟨x,hx,he⟩ := h.feeds hj
  rcases t.cover x with rfl|rfl|rfl
  · exact False.elim (h.no_link t.ij.symm hj hi he)
  · contradiction
  · exact he

theorem Context.parents (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hj : j ∉ P i) (hk : P k=[k]) : False := by
  obtain ⟨⟨a,b⟩,_,ea,eb,ec⟩ := t.names
  let Q := NonErase.normalize P (a,b)
  have hq : Q 2=[2] := normalized_pure (n:=1) (by rw [ec,hk];rfl)
  have ha : Extra.sourceTest Q 0 1=true := by
    apply decide_eq_true
    refine ⟨hq,?_,?_,?_⟩
    · intro hz
      have he := List.count_pos_iff.mpr hz
      unfold Q at he
      rw [counts,ea,eb,List.count_eq_zero_of_not_mem hj] at he
      omega
    · unfold Q;rw [counts,ea,hi]
    · unfold Q;rw [size,ea];exact h.longer hi
  have hn : (Q 1).count 1=(P j).count j := by unfold Q;rw [counts,eb]
  have hc : (P j).count j ≤ 2 := h.proper.1 _
  rcases (show (P j).count j=0 ∨ (P j).count j=1 ∨ (P j).count j=2 by omega) with he|he|he
  · exact h.period a b ha (.inl (hn.trans he))
  · have hh := h.pending a b
    rw [Extra.parent_complete ha (hn.trans he)] at hh
    contradiction
  · apply h.period a b ha
    right
    apply decide_eq_true
    refine ⟨hq,?_,hn.trans he,?_⟩
    · intro hz
      have hne := List.count_pos_iff.mpr hz
      rw [counts,eb,ea,List.count_eq_zero_of_not_mem (h.no_link t.ij.symm he hi)] at hne
      omega
    · rw [size,eb];exact h.longer he

theorem Context.no_incoming (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hk : k ∈ P i) : i ∉ P j := by
  intro hj
  exact h.parents t hi (h.no_return t.ij hi · hj)
    (h.terminal t (h.no_return t.ik hi hk) (h.no_triangle t hi hk hj))

theorem Context.single (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hk : k ∈ P i) : (P j).count j ≤ 1 := by
  have hc : (P j).count j ≤ 2 := h.proper.1 _
  by_cases he : (P j).count j=2
  · exact False.elim (h.parents t hi (h.no_link t.ij hi he)
      (h.terminal t (h.no_return t.ik hi hk)
        (h.no_return t.jk he (h.parallel t hi he))))
  · omega

end ClockSpectra.Decision.SingletonCover
