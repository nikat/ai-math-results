import MSSC.FloorFilterOffsets
import MSSC.FloorFilterChoice
import MSSC.PackPolynomial
import MSSC.PackRoundSchedule

/-! Each cell keeps its own positive kernel multiplicity. Dividing
the common power of two by this multiplicity restores one weight
per original cut, independently of all changes of address. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed MSSC.Pack

abbrev DataSet (C K : Nat) := Fin C → Fin K → Int × Int × Int

variable {C K : Nat} (g : DataSet C K) (cs : List Lane)

def gap (c : Fin C) (u : Fin K) : Int :=
  (g c u).1 + (g c u).2.1 - (g c u).2.2

def pass (c : Fin C) (u : Fin K) : Prop :=
  accept cs (g c u).1 (g c u).2.1 (g c u).2.2

instance (c : Fin C) (u : Fin K) : Decidable (pass g cs c u) := by
  unfold pass accept
  infer_instance

theorem passes_exact (good : Good cs) {c : Fin C} {u : Fin K}
    (z : gap g c u = 0) : pass g cs c u :=
  sum_accept good (by unfold gap at z; omega)

def count (c : Fin C) : Int :=
  accum (List.finRange K) fun u => if pass g cs c u then 1 else 0

def trueCount (c : Fin C) : Int :=
  accum (List.finRange K) fun u => if gap g c u = 0 then 1 else 0

def falseHit (c : Fin C) (u : Fin K) : Prop :=
  pass g cs c u ∧ gap g c u ≠ 0

instance (c : Fin C) (u : Fin K) : Decidable (falseHit g cs c u) := by
  unfold falseHit
  infer_instance

def falseCount (c : Fin C) : Int :=
  accum (List.finRange K) fun u => if falseHit g cs c u then 1 else 0

theorem split_count (good : Good cs) (c : Fin C) :
    count g cs c = trueCount g c + falseCount g cs c := by
  unfold count trueCount falseCount
  rw [← accum_add]
  apply accum_congr
  intro u _
  by_cases z : gap g c u = 0
  · simp [falseHit,z,passes_exact g cs good z]
  · simp [falseHit,z]

def over (live : Fin C → Bool) (f : Fin C → Int) : Int :=
  accum (List.finRange C) fun c => if live c then f c else 0

theorem over_add (live : Fin C → Bool) (f h : Fin C → Int) :
    over live (fun c => f c+h c) = over live f + over live h := by
  unfold over
  rw [← accum_add]
  apply accum_congr
  intro i _
  split <;> simp

def corrected (κ : Fin C → Nat) (c : Fin C) := (κ c : Int) * count g cs c

def normalize (f : Fin C → Int) (live : Fin C → Bool) (κ : Fin C → Nat) (l : Nat) :=
  over live fun c => (↑(2^l / κ c : Nat) : Int) * f c

def score (live : Fin C → Bool) (κ : Fin C → Nat) (l : Nat) :=
  normalize (corrected g cs κ) live κ l

theorem normalize_eq {f : Fin C → Int} {κ : Fin C → Nat} {l : Nat}
    (live : Fin C → Bool) (div : ∀ c, κ c ∣ 2^l)
    (eq : ∀ c, live c = true → f c = corrected g cs κ c) :
    normalize f live κ l = (↑(2^l : Nat) : Int) * over live (count g cs) := by
  unfold normalize over
  rw [← mul_accum]
  apply accum_congr
  intro c _
  by_cases p : live c = true
  · simp only [p,ite_true,eq c p,corrected,← Int.mul_assoc,
      ← Int.natCast_mul,Nat.div_mul_cancel (div c)]
  · simp [p]

theorem score_eq {κ : Fin C → Nat} {l : Nat} (live : Fin C → Bool)
    (div : ∀ c, κ c ∣ 2^l) (good : Good cs) :
    score g cs live κ l =
      (↑(2^l : Nat) : Int) * (over live (trueCount g)+over live (falseCount g cs)) := by
  rw [score,normalize_eq g cs live div (fun _ _ => rfl),← over_add]
  have eq := funext (split_count g cs good)
  rw [eq]

end MSSC.Edition2.Rounds
