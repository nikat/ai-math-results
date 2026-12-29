import ClockSpectra.ExtraDirect

/-! Additional nonclosed critical singleton branches. Letter 0 is the
critical source, letter 2 copies itself and letter 1 is an independent
critical source or a parent. A caller may permute the alphabet. -/
namespace ClockSpectra.Extra
open Profile

def period (P : Rules) (i : Letter) := (P i).length - 1

def sourceTest (P : Rules) (i j : Letter) : Bool :=
  decide (P 2 = [2] ∧ j ∉ P i ∧ (P i).count i = 2 ∧ 2 < (P i).length)

def fallback (P : Rules) : Option Label :=
  if diverges P 0 1 then some (Binary.binary (Prune.delete P 0))
  else none

def check (P : Rules) : Option Label :=
  let q := period P 0
  let r := period P 1
  if sourceTest P 0 1 then
    if (P 1).count 1 = 1 then some .I
    else if (P 1).count 1 = 0 then
      if (stripe true (P 0)).count 0 = 1 then some (directClass P q)
      else if Nat.gcd q (drift P q).natAbs ≠ 1 then some .I
      else fallback P
    else if sourceTest P 1 0 then
      if Nat.gcd q r ≠ 1 then some .I
      else if (stripe true (P 0)).count 0 = 1 ∧ (stripe true (P 1)).count 1 = 1 then some .II
      else fallback P
    else none
  else none

variable {P : Rules} {i j : Letter}

theorem test_source (hc : ∀ x, x = i ∨ x = j ∨ x = 2) (hn : i ≠ j) (he : 2 ≠ j)
    (h : sourceTest P i j = true) : Source P i j (period P i) := by
  obtain ⟨h₂,h₁,h₀,hl⟩ := of_decide_eq_true h
  exact ⟨hc,hn,he,h₂,h₁,h₀,by unfold period;omega,by unfold period;omega⟩

theorem divergent {q} (ha : Source P i j q) (hd : diverges P i j = true) :
    ¬Bounded P [i] := by
  have hq : clone P j i = P i := by simp [clone,ha.ne]
  have he : diverges (clone P j) i j = true := by simpa [diverges,hq] using hd
  have hn := divergent_aux ha.base (by rw [hq,ha.len];omega) he
  rw [hq] at hn
  rintro ⟨K,hK⟩
  apply hn
  refine ⟨K,fun xs => ?_⟩
  rw [ha.same ha.closed]
  simpa [run,sweep] using hK (false::xs)

theorem fallback_sound {q} {c : Label} (ha : Source P 0 1 q) (h : fallback P = some c) :
    HasClass P c := by
  unfold fallback at h
  split at h
  next hd => cases h; exact Prune.binary_reduction (divergent ha hd)
  next => contradiction

theorem check_sound {c : Label} (h : check P = some c) : HasClass P c := by
  simp only [check] at h
  split at h
  next ha =>
    have a := test_source (by decide) (by decide) (by decide) ha
    split at h
    next h₁ => cases h; exact a.parent h₁
    next =>
      split at h
      next h₀ =>
        split at h
        next hs => cases h; exact Direct.correct ⟨a,h₀,a.shift hs⟩
        next =>
          split at h
          next hg => cases h; exact a.direct h₀ hg
          next => exact fallback_sound a h
      next =>
        split at h
        next hb =>
          have b := test_source (by decide) (by decide) (by decide) hb
          split at h
          next hg => cases h; exact independent a b hg
          next hg =>
            split at h
            next hs =>
              cases h
              apply constant_yes (a.shift hs.1) a.large (b.shift hs.2) a.unit
              rw [show (1 - (period P 1 : Int) - 1).natAbs = period P 1 by omega]
              exact Classical.byContradiction hg
            next => exact fallback_sound a h
        next => contradiction
  next => contradiction

theorem parent_complete (ha : sourceTest P 0 1 = true) (hb : (P 1).count 1 = 1) :
    check P = some .I := by simp [check,ha,hb]

theorem direct_complete (ha : sourceTest P 0 1 = true) (hb : (P 1).count 1 = 0)
    (hs : (stripe true (P 0)).count 0 = 1) :
    check P = some (directClass P (period P 0)) := by simp [check,ha,hb,hs]

theorem independent_complete (ha : sourceTest P 0 1 = true) (hb : sourceTest P 1 0 = true)
    (hs : (stripe true (P 0)).count 0 = 1) (ht : (stripe true (P 1)).count 1 = 1) :
    ∃ c, check P = some c := by
  obtain ⟨_,_,hh,_⟩ := of_decide_eq_true hb
  simp [check,ha,hb,hh,hs,ht]
  split <;> exact ⟨_,rfl⟩

end ClockSpectra.Extra


namespace ClockSpectra.Extra
open Profile
variable {P : Rules}

/-- The remaining direct-parent cases have both source copies on one
stripe, no zero-gap divergence and no common length divisor. -/
theorem remaining_direct (ha : sourceTest P 0 1 = true) (hb : (P 1).count 1 = 0)
    (h : check P = none) :
    (stripe true (P 0)).count 0 ≠ 1 ∧
    Nat.gcd (period P 0) (drift P (period P 0)).natAbs = 1 ∧
    diverges P 0 1 = false := by
  have hs : (stripe true (P 0)).count 0 ≠ 1 := by
    intro he; rw [direct_complete ha hb he] at h; contradiction
  refine ⟨hs,?_⟩
  by_cases hg : Nat.gcd (period P 0) (drift P (period P 0)).natAbs = 1
  · refine ⟨hg,?_⟩
    cases hv : diverges P 0 1
    · rfl
    · simp [check,ha,hb,hs,hg,fallback,hv] at h
  · simp [check,ha,hb,hs,hg] at h

theorem remaining_independent (ha : sourceTest P 0 1 = true) (hb : sourceTest P 1 0 = true)
    (h : check P = none) :
    Nat.gcd (period P 0) (period P 1) = 1 ∧
    ¬((stripe true (P 0)).count 0 = 1 ∧ (stripe true (P 1)).count 1 = 1) ∧
    diverges P 0 1 = false := by
  obtain ⟨_,_,hh,_⟩ := of_decide_eq_true hb
  have hs : ¬((stripe true (P 0)).count 0 = 1 ∧ (stripe true (P 1)).count 1 = 1) := by
    intro he
    obtain ⟨c,hc⟩ := independent_complete ha hb he.1 he.2
    rw [hc] at h; contradiction
  by_cases hg : Nat.gcd (period P 0) (period P 1) = 1
  · refine ⟨hg,hs,?_⟩
    cases hv : diverges P 0 1
    · rfl
    · simp [check,ha,hb,hh,hs,hg,fallback,hv] at h
  · simp [check,ha,hb,hh,hg] at h

end ClockSpectra.Extra

