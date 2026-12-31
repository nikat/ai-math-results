import HeapBounds.Coefficient
import HeapBounds.Score

/-! Projection of the empirical polynomial prices onto individual scores.
Only the action on polynomials is used to evaluate the limiting coefficients. -/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

namespace Score

theorem ex_add (i : ℕ) (f g : ℝ → ℝ) :
    extract i (fun q => f q + g q) = extract i f + extract i g :=
  map_add _ _ _

theorem ex_sub (i : ℕ) (f g : ℝ → ℝ) :
    extract i (fun q => f q - g q) = extract i f - extract i g :=
  map_sub _ _ _

theorem ex_mul (i : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    extract i (fun q => a * f q) = a * extract i f := by
  exact map_smul (extract i) a f

theorem ex_div (i : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    extract i (fun q => f q / a) = extract i f / a := by
  simp only [div_eq_inv_mul,ex_mul]

theorem ex_const (i : ℕ) (a : ℝ) :
    extract i (fun _ => a) = if i = 0 then a else 0 := by
  have h := ex_mul i a (fun q => q^0)
  rw [extract_pow] at h
  simpa using h

theorem ex_one (i : ℕ) : extract i (fun q => q) = if i = 1 then 1 else 0 := by
  simpa using extract_pow i 1

theorem ex_slope (i : ℕ) (a : ℝ) :
    extract i (HMul.hMul a) = a * (if i = 1 then 1 else 0) := by
  rw [← ex_one]
  exact ex_mul i a (fun q => q)

def coeffCount (later : Bool) (i : ℕ) : Count :=
  matchCost (fun c => extract i (fun q => score q later c))
    (extract i (fun q => pair q later 3 3)) (extract i (fun q => pair q later 2 3))

theorem forecast_coeff (later : Bool) (i : ℕ) :
    Forecast (coeffCount later i) (extract i (fun q => total q later)) := by
  have h := forecast_match (fun c => extract i (fun q => score q later c))
    (extract i (fun q => pair q later 3 3)) (extract i (fun q => pair q later 2 3))
  simp only [matchRate,ready_law] at h
  simp only [total,combine,ready_law,ex_add,ex_sub,ex_div,ex_mul]
  exact h

def ind (i j : ℕ) : ℝ := if i = j then 1 else 0

def weightA (i : ℕ) : ℝ :=
  (96096*ind i 1 + 37380*ind i 2 + 539904*ind i 3 +
    842354*ind i 4 + 1422114*ind i 5 + 685776*ind i 6 + 3454296*ind i 7 +
    340044*ind i 8 + 612036*ind i 9 + 16000*ind i 10 + 72000*ind i 11) / 18309375

theorem before_coeff (i : ℕ) : Forecast (coeffCount false i) (weightA i) := by
  have h := forecast_coeff false i
  simp only [before_exact,before,ex_div,ex_add,ex_mul,ex_slope,extract_pow] at h
  exact h

def weightB (i : ℕ) : ℝ :=
  ((if i = 0 then 202888 else 0) + 3241296*ind i 1 + 6427860*ind i 2 + 15408288*ind i 3 +
    16978880*ind i 4 + 50527431*ind i 5 + 24432462*ind i 6 + 40868451*ind i 7 +
    38046568*ind i 8 + 10074612*ind i 9 + 4100252*ind i 10 + 1032000*ind i 11 +
    288000*ind i 12) / 567590625

theorem after_coeff (i : ℕ) : Forecast (coeffCount true i) (weightB i) := by
  have h := forecast_coeff true i
  simp only [after_exact,after,ex_div,ex_add,ex_mul,ex_slope,extract_pow,ex_const] at h
  exact h


/- The first score polynomial has limiting constant term zero.
   Inputs of its lower clipping are always nonnegative, even at that boundary. -/
private inductive Poly : (ℝ → ℝ) → Prop
  | power (n : ℕ) : Poly (fun x => x^n)
  | plus {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | scale (a : ℝ) {f} : 0 ≤ a → Poly f → Poly (fun x => a * f x)

namespace Poly
variable {f g : ℝ → ℝ}

private theorem coeff (p : Poly f) (i : ℕ) : 0 ≤ extract i f := by
  induction p with
  | power n => rw [extract_pow]; split <;> norm_num
  | plus h j ih ij => rw [ex_add]; exact add_nonneg ih ij
  | scale a ha h ih => rw [ex_mul]; exact mul_nonneg ha ih

private theorem times (p : Poly f) (q : Poly g) : Poly (fun x => f x * g x) := by
  induction p with
  | power n =>
    induction q with
    | power m => simp only [← pow_add]; exact .power _
    | plus _ _ h i => simp only [mul_add]; exact .plus h i
    | scale a ha _ h => simp only [mul_left_comm _ a]; exact .scale a ha h
  | plus _ _ h i => simp only [add_mul]; exact .plus h i
  | scale a ha _ h => simp only [mul_assoc]; exact .scale a ha h

private theorem constant (c : ℝ) (hc : 0 ≤ c) : Poly (fun _ => c) := by
  simpa using Poly.scale c hc (.power 0)

private theorem identity : Poly (fun x => x) := by simpa using Poly.power 1

private theorem fraction (p : Poly f) (c : ℝ) (hc : 0 ≤ c) : Poly (fun x => f x / c) := by
  simp only [div_eq_inv_mul]
  exact .scale _ (inv_nonneg.mpr hc) p

private theorem choice (c : Prop) [Decidable c] (p : Poly f) (q : Poly g) :
    Poly (fun x => if c then f x else g x) := by
  by_cases h : c
  · simpa only [h,ite_true]
  · simpa only [h,ite_false]

end Poly

set_option maxHeartbeats 12000000 in
private theorem scorePoly (c : ℕ) : Poly (fun q => score q false c) := by
  simp only [score,onT,onU,plainPair,mergeScore,guardedA,Bool.false_eq_true,ite_false,
    afterT,stay,visit,pick,once,byLeaf,fresh,mark]
  repeat' first
    | exact Poly.identity
    | (apply Poly.constant; positivity)
    | exact Poly.power _
    | apply Poly.plus
    | apply Poly.fraction
    | apply Poly.times
    | apply Poly.choice
    | positivity

set_option maxHeartbeats 4000000 in
private theorem pairPoly (i j : ℕ) : Poly (fun q => pair q false i j) := by
  simp only [pair,plainPair,mergeScore,Bool.false_eq_true,ite_false,
    stay,visit,pick,once,byLeaf,fresh,mark,ite_true]
  repeat' first
    | exact Poly.identity
    | (apply Poly.constant; positivity)
    | exact Poly.power _
    | apply Poly.plus
    | apply Poly.fraction
    | apply Poly.times
    | apply Poly.choice
    | positivity

open Partners

theorem prior_nonneg (i k : ℕ) (s : Sample k) : 0 ≤ coeffCount false i k s := by
  have a (c : ℕ) := (scorePoly c).coeff i
  have b (u v : ℕ) := (pairPoly u v).coeff i
  have n (X : Raw) : 0 ≤ norm X k s := by unfold norm units; positivity
  have norm_le_local {a b : ℕ} (h : a ≤ b) : units k a ≤ units k b := by
    unfold units
    gcongr
  unfold coeffCount matchCost bookedFee
  rw [← norm_use18,← norm_use13,← norm_mixed]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ (mul_nonneg (a _) (n _)))
    (mul_nonneg (a _) (n _))) (mul_nonneg (b _ _) (n _))) (mul_nonneg (b _ _) (n _))
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (a _) (sub_nonneg.mpr (norm_le_local (booking_mono k s (Nat.le_succ j))))

end Score

end
end HeapBounds.Inventory.Lower.ThirtyOne

#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.prior_nonneg
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.before_coeff
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.after_coeff

