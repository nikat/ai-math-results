import ClockSpectra.CoupledFinite
import ClockSpectra.RayCases
import ClockSpectra.ProfileGrowth
import ClockSpectra.ProfileAffine
import ClockSpectra.ProfilesList

/-!
# The entire finite reduction for two coupled productive letters

A table with an eraser may have arbitrarily long right sides. The
profile list has 388 critical and 24 exceptional subcritical cases.
-/
namespace ClockSpectra.Profile

def answers : Answers := rayCases ++ finiteCases

theorem answers_correct : Correct 9 answers :=
  rayCases_correct.append finiteCases_correct

def check (g : Pair) : Option Label :=
  if parityTest g || affine g then some .II else
  match lookup answers g with
  | some c => some c
  | none => if grows g then some .II else none

theorem check_sound {g : Pair} {c : Label} (h : check g = some c) : Resolved g c 9 := by
  unfold check at h
  split at h
  next hs =>
    cases h
    exact (Bool.or_eq_true_iff.mp hs).elim by_parity affine_sound
  next =>
    cases hl : lookup answers g with
    | some a =>
      rw [hl] at h
      cases h
      exact lookup_sound answers_correct hl
    | none =>
      rw [hl] at h
      simp only at h
      split at h
      next hg => cases h; exact grows_sound hg
      next => contradiction

def covered (i j k l : Nat) : Bool :=
  (profiles i j k l).all fun g => (check g).isSome

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem covered_sub : covered 0 1 2 0 = true := by decide +kernel
theorem covered_1111 : covered 1 1 1 1 = true := by decide +kernel
theorem covered_1120 : covered 1 1 2 0 = true := by decide +kernel
theorem covered_1210 : covered 1 2 1 0 = true := by decide +kernel
theorem covered_0140 : covered 0 1 4 0 = true := by decide +kernel
theorem covered_0220 : covered 0 2 2 0 = true := by decide +kernel

theorem covered_all {i j k l : Nat} (h : (i,j,k,l) ∈ shapes) : covered i j k l = true := by
  simp [shapes,Prune.criticalRows] at h
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩
  · exact covered_sub
  · exact covered_1111
  · exact covered_1120
  · exact covered_1210
  · exact covered_0140
  · exact covered_0220

theorem check_complete (P : Rules)
    (h : ((P 0).count 0,(P 0).count 1,(P 1).count 0,(P 1).count 1) ∈ shapes) :
    (check (profile P)).isSome = true :=
  List.all_eq_true.mp (covered_all h) _ (profiles_complete P)

def criticalProfiles : List Pair :=
  Prune.criticalRows.flatMap fun (i,j,k,l) => profiles i j k l

def lateProfiles := criticalProfiles.filter fun g =>
  !(parityTest g || affine g) && (lookup answers g).isNone

open Growth in
/-- Exactly 44 critical profiles reach growth, with disjoint copy and trail tests. -/
theorem growth_counts : (criticalProfiles.length, lateProfiles.length,
    (lateProfiles.filter powers).length, (lateProfiles.filter trails).length,
    (lateProfiles.filter fun g => powers g && trails g).length)
    = (388,44,40,4,0) := by decide +kernel

end ClockSpectra.Profile
