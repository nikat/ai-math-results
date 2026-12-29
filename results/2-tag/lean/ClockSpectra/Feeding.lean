import ClockSpectra.SingletonCoverBase
import ClockSpectra.EqualLump
import ClockSpectra.TraceFourSolve
import ClockSpectra.EqualLink

/-! Exhaustion of the critical source pairs in a common orientation. -/
namespace ClockSpectra.Decision
open Profile (Rules Letter)
open SingletonCover

variable {P : Rules} {i j k : Letter}

def Ordered (P : Rules) (i j : Letter) :=
  (P j).count j < (P i).count i ∨
    ((P i).count i = (P j).count j ∧ (P i).count j ≤ (P j).count i)

theorem FeedingPair.reverse (h : FeedingPair P i j k) : FeedingPair P j i k :=
  ⟨h.ne.symm,h.jk,h.ik,h.copy,h.feeds.symm,h.bb,h.aa,h.ba,h.ab,by
    rw [Nat.mul_comm,h.critical,Nat.mul_comm]⟩

theorem FeedingPair.orient (h : FeedingPair P i j k) :
    ∃ i j, FeedingPair P i j k ∧ Ordered P i j := by
  by_cases e : Ordered P i j
  · exact ⟨i,j,h,e⟩
  · exact ⟨j,i,h.reverse,by unfold Ordered at *;omega⟩

theorem FeedingPair.normalize (h : FeedingPair P i j k) (ho : Ordered P i j) :
    ∃ t, FeedingPair (NonErase.normalize P t) 0 1 2 ∧ Ordered (NonErase.normalize P t) 0 1 := by
  obtain ⟨t,_,e₀,e₁,e₂⟩ := Triple.names (show Triple i j k from ⟨h.ne,h.ik,h.jk⟩)
  refine ⟨t,⟨by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply normalized_pure (n:=1)
    rw [e₂];exact h.copy
  · simp only [←List.count_pos_iff,counts,e₀,e₁,e₂]
    simpa only [List.count_pos_iff] using h.feeds
  · rw [counts,e₀];exact h.aa
  · rw [counts,e₁];exact h.bb
  · rw [counts,e₀,e₁];exact h.ab
  · rw [counts,e₀,e₁];exact h.ba
  · simp only [counts,e₀,e₁];exact h.critical
  · simp only [Ordered,counts,e₀,e₁];exact ho

theorem factors {a b n : Nat} (hx : 0 < a) (hy : 0 < b)
    (he : a*b = n) (hn : n ≤ 4) :
    a = 1 ∧ b = n ∨ a = 2 ∧ 2*b = n ∨ a = 3 ∧ n = 3 ∧ b = 1 ∨
    a = 4 ∧ n = 4 ∧ b = 1 := by
  have le := Nat.le_mul_of_pos_right a hy
  rcases (show a=1 ∨ a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl|rfl <;> omega

abbrev FourRows (P : Rules) := P 2 = [2] ∧ (P 0).count 0 = 0 ∧
  (P 0).count 1 = 1 ∧ (P 1).count 0 = 4 ∧ (P 1).count 1 = 0

theorem fourRows (h : FourRows P) : Trace.Four.Pattern P :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def fourStage : Stage where
  run P := if h : FourRows P then some (Trace.Four.classify (fourRows h)) else none
  sound := by
    intro P c h
    split at h
    next e => cases h;exact Trace.Four.classify_correct (fourRows e)
    next => contradiction

def traceStage : Stage := ⟨Trace.recognize,Trace.recognize_sound⟩
def crossed : Stage := ⟨DoubleLump.recognize,DoubleLump.recognize_sound⟩
def concentrated : Stage := ⟨EqualLump.recognize,EqualLump.recognize_sound⟩
def separated : Stage := ⟨EqualLink.recognize,EqualLink.recognize_sound⟩
def pairStage := traceStage.thenTry (crossed.thenTry (fourStage.thenTry
  (concentrated.thenTry separated)))

theorem pair_miss (h : FeedingPair P 0 1 2) (ho : Ordered P 0 1)
    (hn : pairStage.run P = none) :
    EqualLump.Balanced P ∧ (2 < (P 0).length ∨ 2 < (P 1).length) ∧
    (∀ i, EqualLump.arity P i = 1) ∧ EqualLink.recognize P = none := by
  simp only [pairStage,thenTry_none] at hn
  obtain ⟨ht,hd,hf,hc,hs⟩ := hn
  have hx := h.ab
  have hy := h.ba
  have ha := h.aa
  have hb := h.bb
  have he := h.critical
  have hp : 0 < (P 0).count 2 + (P 1).count 2 := by
    have := h.feeds
    simp only [←List.count_pos_iff] at this
    omega
  unfold Ordered at ho
  rcases (show ((P 0).count 0 = 0 ∧ (P 1).count 1 = 0) ∨
      ((P 0).count 0 = 1 ∧ (P 1).count 1 = 0) ∨
      ((P 0).count 0 = 1 ∧ (P 1).count 1 = 1) by omega) with
    ⟨e,g⟩|⟨e,g⟩|⟨e,g⟩
  · rw [e,g] at he
    have := factors hx hy he (by decide)
    by_cases h1 : (P 0).count 1 = 1
    · have hu : FourRows P := ⟨h.copy,e,h1,by omega,g⟩
      simp [fourStage,hu] at hf
    obtain ⟨c,ec⟩ := DoubleLump.recognize_complete h.copy e (by omega) (by omega) g
    change DoubleLump.recognize _ = none at hd
    rw [hd] at ec;contradiction
  · rw [e,g] at he
    have := factors hx hy he (by decide)
    have hq : Trace.excludes P = true :=
      decide_eq_true ⟨h.copy,g,.inl ⟨e,hp,by omega⟩⟩
    simp [traceStage,Trace.recognize,hq] at ht
  · rw [e,g] at he
    have := factors hx hy he (by decide)
    have ha' : EqualLump.Balanced P := ⟨h.copy,e,by omega,by omega,g⟩
    refine ⟨ha',?_,EqualLump.split_only ha' hc,hs⟩
    have := Trace.length_counts (P 0)
    have := Trace.length_counts (P 1)
    omega

theorem pair_complete_of (ha : EqualLink.CompleteOdd)
    (h : FeedingPair P i j k) (hn : pairStage.renamed.run P = none) : False := by
  obtain ⟨u,v,hp,ho⟩ := h.orient
  obtain ⟨⟨a,b⟩,hp',ho'⟩ := hp.normalize ho
  obtain ⟨⟨hc,aa,ab,ba,bb⟩,hl,hs,he⟩ := pair_miss hp' ho' (renamed_none hn a b)
  obtain ⟨_,hg⟩ := EqualLink.recognize_complete_of ha hc aa ab ba bb hl hs
  rw [he] at hg;contradiction
end ClockSpectra.Decision
