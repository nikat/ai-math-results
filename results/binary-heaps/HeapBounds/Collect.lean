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


end Score

end
end HeapBounds.Inventory.Lower.ThirtyOne

#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.before_coeff
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.after_coeff

