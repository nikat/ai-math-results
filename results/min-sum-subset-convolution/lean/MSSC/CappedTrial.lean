import MSSC.JointStage

/-!
A trial only needs to detect the first report above the allowance.
The scan is tail recursive and neither builds a list of matches nor
inspects further events after the first excess report. The score for
accepted choices remains the original visible score.
-/
namespace MSSC.Joint
open Select

private def remaining (p : Nat) (c : Choice) : Nat → List Event → Nat
  | 0, _ => 0
  | k+1, [] => k+1
  | k+1, e :: es =>
    if hit p c e then remaining p c k es else remaining p c (k+1) es

private theorem remaining_eq (p : Nat) (c : Choice) (k : Nat) (es : List Event) :
    remaining p c k es = k - (es.filter (hit p c)).length := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero => simp [remaining]
    | succ k =>
      cases h : hit p c e <;> simp [remaining,h,ih]

/-- An allowance of t reports permits observing at most t+1 hits.
The additional hit certifies rejection. -/
def cappedHits (t p : Nat) (c : Choice) (es : List Event) : Nat :=
  t+1 - remaining p c (t+1) es

theorem cappedHits_eq (t p : Nat) (c : Choice) (es : List Event) :
    cappedHits t p c es = min (t+1) (es.filter (hit p c)).length := by
  rw [cappedHits,remaining_eq]
  omega

theorem cappedHits_le (t p : Nat) (c : Choice) (es : List Event) :
    cappedHits t p c es ≤ t+1 := by
  rw [cappedHits_eq]
  exact Nat.min_le_left _ _

theorem cappedHits_stop {t p : Nat} {c : Choice} {es : List Event}
    (h : t < (es.filter (hit p c)).length) (tail : List Event) :
    cappedHits t p c (es ++ tail) = t+1 := by
  rw [cappedHits_eq,List.filter_append,List.length_append]
  omega

def trialHits (A m p : Nat) (P : Pool) (c : Choice) : Nat :=
  if m = 0 then 0 else cappedHits (A*P.cap/m) p c P.events

theorem trialHits_le (A m p : Nat) (P : Pool) (c : Choice) :
    trialHits A m p P c ≤ A*P.cap/m + 1 := by
  unfold trialHits
  split
  · exact Nat.zero_le _
  · exact cappedHits_le _ _ _ _

def cappedAllowed (A m p : Nat) (P : Pool) (c : Choice) : Bool :=
  decide (trialHits A m p P c ≤ A*P.cap/m)

theorem cappedAllowed_eq (A m p : Nat) (P : Pool) (c : Choice) :
    cappedAllowed A m p P c = allowed A m p P c := by
  by_cases h : m = 0
  · simp [cappedAllowed,trialHits,allowed,h]
  apply Bool.eq_iff_iff.mpr
  simp only [cappedAllowed,trialHits,ite_eq_right h,cappedHits_eq,allowed,
    decide_eq_true_eq]
  simp only [applyDigit]
  rw [Nat.mul_comm m,←Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
  omega

theorem trialHits_accepted {A m p : Nat} {P : Pool} {c : Choice} (hm : 0 < m)
    (accepted : cappedAllowed A m p P c = true) :
    trialHits A m p P c = (applyDigit p c P).events.length := by
  rw [cappedAllowed,decide_eq_true_eq] at accepted
  rw [trialHits,ite_eq_right (Nat.ne_of_gt hm),cappedHits_eq] at accepted ⊢
  simp only [applyDigit]
  omega

theorem trialHits_rejected {A m p : Nat} {P : Pool} {c : Choice}
    (rejected : cappedAllowed A m p P c = false) :
    trialHits A m p P c = A*P.cap/m + 1 := by
  rw [cappedAllowed,decide_eq_false_iff_not] at rejected
  have bound := trialHits_le A m p P c
  omega

theorem cappedTrials_eq (A m p : Nat) (P : Pool) (cs : List Choice) :
    cs.filter (cappedAllowed A m p P) = cs.filter (allowed A m p P) :=
  List.filter_congr (fun c _ => cappedAllowed_eq A m p P c)

def cappedChoose (D B A m p : Nat) (g P : Pool) (rest : List Pool) : Choice :=
  best (score p (flatten D (g :: P :: rest)))
    ((choices p B).filter (cappedAllowed A m p P))

/-- Both the winning choice and the tie-breaking order are preserved. -/
theorem cappedChoose_eq (D B A m p : Nat) (g P : Pool) (rest : List Pool) :
    cappedChoose D B A m p g P rest = choose D B A m p g P rest := by
  rw [cappedChoose,cappedTrials_eq,choose]

end MSSC.Joint
