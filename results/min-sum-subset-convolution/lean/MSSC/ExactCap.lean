import MSSC.ExactStage

/-! Abort as soon as the current map has produced one report more
than its allowance. No score is required for a failed trial. -/
namespace MSSC.ExactFilter
open Joint
open Select (Event)

private def remaining (Q : Nat) : Nat → List Event → Nat
  | 0, _ => 0
  | k+1, [] => k+1
  | k+1, e :: es =>
    if keep Q e then remaining Q k es else remaining Q (k+1) es

private theorem remaining_eq (Q : Nat) (k : Nat) (es : List Event) :
    remaining Q k es = k - (es.filter (keep Q)).length := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero => simp [remaining]
    | succ k =>
      cases h : keep Q e <;> simp [remaining,h,ih]

/-- An allowance of t reports permits observing at most t+1 hits.
The additional hit certifies rejection. -/
def cappedHits (t Q : Nat) (es : List Event) : Nat :=
  t+1 - remaining Q (t+1) es

theorem cappedHits_eq (t Q : Nat) (es : List Event) :
    cappedHits t Q es = min (t+1) (es.filter (keep Q)).length := by
  rw [cappedHits,remaining_eq]
  omega

theorem cappedHits_le (t Q : Nat) (es : List Event) :
    cappedHits t Q es ≤ t+1 := by
  rw [cappedHits_eq]
  exact Nat.min_le_left _ _

theorem cappedHits_stop {t Q : Nat} {es : List Event}
    (h : t < (es.filter (keep Q)).length) (tail : List Event) :
    cappedHits t Q (es ++ tail) = t+1 := by
  rw [cappedHits_eq,List.filter_append,List.length_append]
  omega

def capped (D A m Q : Nat) (g P : Pool) (rest : List Pool) (q : Nat) : Option Nat :=
  let t := A * P.cap / m
  if m = 0 ∨ cappedHits t (Q*q) P.events ≤ t then some (value (Q*q) (flatten D (g::P::rest)))
  else none

theorem capped_eq (D A m Q : Nat) (g P : Pool) (rest : List Pool) :
    capped D A m Q g P rest = test D A m Q g P rest := by
  funext q
  by_cases hz : m = 0
  · simp [capped,test,hz]
  have eq : cappedHits (A * P.cap / m) (Q*q) P.events ≤ A * P.cap / m ↔
      m * count (Q*q) P ≤ A * P.cap := by
    rw [cappedHits_eq,Nat.mul_comm m,←Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)]
    unfold count
    omega
  simp only [capped,test,hz,false_or,eq]

theorem capped_pick (D B A m Q u : Nat) (g P : Pool) (rest : List Pool) :
    ((scan (capped D A (m*u) Q g P rest) (limit (B*u))).getD (0,0)).1 =
    pick D B A m Q u g P rest := by rw [capped_eq]; rfl

end MSSC.ExactFilter
