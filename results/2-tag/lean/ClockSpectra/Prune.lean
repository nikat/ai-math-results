import ClockSpectra.PruneCost
import ClockSpectra.PruneParity
import ClockSpectra.PruneOdd

/-!
# Verified first stage of the recognition algorithm

The return value none leaves a table to the subsequent case analysis.
For a nonerasing table reaching that point, the determinant is zero and
all proper principal minors are nonnegative.
-/
namespace ClockSpectra.Prune

/-- Candidate weights for critical singletons and irreducible pairs. -/
def candidates (P : Rules) : List (Fin 3 → Nat) :=
  (letters 3).map mark ++ (letters 3).flatMap fun i =>
    (letters 3).map fun j => pairWeight i j (entry P i j) (gap P i)

/-- Spreading a downstream potential across paths of length at most two
makes a single strict inequality visible to upstream letters. -/
def spread (P : Rules) (q r : Fin 3 → Nat) (i : Fin 3) :=
  mass r (letters 3) * (q i + applyM P q i + applyM P (applyM P q) i)

def linkTest (P : Rules) (i : Fin 3) : Bool :=
  (candidates P).any fun r => decide (0 < r i) &&
    (candidates P).any fun q => checkDrift P (spread P q r) r

theorem linkTest_sound {P : Rules} {i : Fin 3} (h : linkTest P i = true) :
    ¬ Bounded P [i] := by
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
  obtain ⟨hi,hq⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨q,_,ht⟩ := List.any_eq_true.mp hq
  exact checkDrift_sound ht (of_decide_eq_true hi)

def linkDrop (P : Rules) : Option (Fin 3) := (letters 3).find? (linkTest P)

theorem linkDrop_sound {P : Rules} {i : Fin 3} (h : linkDrop P = some i) :
    ¬ Bounded P [i] := linkTest_sound (List.find?_some h)

def recognize (P : Rules) : Option Label :=
  if allEven P then some (evenClass P)
  else if parityTest P || detClassI P then some .I
  else match removeOne P with
    | some i => some (Binary.binary (delete P i))
    | none => match linkDrop P with
      | some i => some (Binary.binary (delete P i))
      | none => none

theorem recognize_sound {P : Rules} {c : Label} (h : recognize P = some c) :
    HasClass P c := by
  unfold recognize at h
  split at h
  next he => cases h; exact evenClass_correct he
  next =>
    split at h
    next hz =>
      cases h
      rcases Bool.or_eq_true_iff.mp hz with hp|hd
      · exact parityTest_sound hp
      · exact detClassI_sound hd
    next =>
      split at h
      next i hi => cases h; exact binary_reduction (removeOne_sound hi)
      next =>
        split at h
        next i hi => cases h; exact binary_reduction (linkDrop_sound hi)
        next => contradiction

theorem remaining {P : Rules} (h : recognize P = none) :
    Proper P ∧ allEven P = false ∧ parityTest P = false ∧
    ((∃ i, P i = []) ∨ positiveTerm P = negativeTerms P) := by
  unfold recognize at h
  split at h
  next => contradiction
  next hn =>
    split at h
    next => contradiction
    next ht =>
      cases hr : removeOne P with
      | some i => simp [hr] at h
      | none =>
        have hP := removeOne_none hr
        have hp : parityTest P = false := Bool.eq_false_iff.mpr
          (fun he => ht (Bool.or_eq_true_iff.mpr (.inl he)))
        have hd : detClassI P ≠ true := fun he => ht (Bool.or_eq_true_iff.mpr (.inr he))
        refine ⟨hP,Bool.eq_false_iff.mpr hn,hp,?_⟩
        by_cases he : ∃ i, P i = []
        · exact .inl he
        right
        apply Nat.le_antisymm
        · apply Nat.le_of_not_gt
          intro hpos
          apply hd
          refine Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mpr ?_))
          intro i _
          apply decide_eq_true
          have := adj_balance P hP i
          exact ⟨fun hi => he ⟨i,hi⟩,by omega⟩
        · apply Nat.le_of_not_gt
          intro hneg
          apply hd
          simp only [detClassI,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
            decide_eq_true_eq,mem_letters,forall_const]
          exact .inr ⟨⟨hP.1,hP.2⟩,hneg⟩

end ClockSpectra.Prune
