import HeapBounds.Truncation

/-!
The summands are external fixed-point data. Each integer in a row is
rounded *down*, including negative prices. The kernel checks the row
sum and the integer division, and propagates a one-unit interval for
each individual term. It does not evaluate the local price oracle.
-/
namespace HeapBounds.TermCheck
open Truncation

/-- An ordered list of independently rounded terms whose exact sum is c. -/
inductive Supports : List ℤ → ℝ → Prop where
  | nil : Supports [] 0
  | cons {v : ℤ} {a c : ℝ} {l : List ℤ}
      (lo : (v:ℝ) ≤ 10^32 * a) (hi : 10^32 * a ≤ (v:ℝ) + 1)
      (tail : Supports l c) : Supports (v::l) (a+c)

theorem Supports.bounds {l : List ℤ} {c : ℝ} (h : Supports l c) :
    (l.sum : ℝ) ≤ 10^32*c ∧ 10^32*c ≤ (l.sum : ℝ) + l.length := by
  induction h with
  | nil => simp
  | cons lo hi _ ih =>
    simp only [List.sum_cons,List.length_cons,Int.cast_add,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [ih.1,ih.2]

def Contained (l : List ℤ) (z : ℤ) : Prop :=
  z*10^13 ≤ l.sum ∧ l.sum + l.length < (z+1)*10^13

instance (l : List ℤ) (z : ℤ) : Decidable (Contained l z) := by
  unfold Contained
  infer_instance

theorem Supports.center {l : List ℤ} {z : ℤ} {c : ℝ}
    (h : Supports l c) (v : Contained l z) : CenterCheck (z:ℝ) c := by
  obtain ⟨a,b⟩ := h.bounds
  have hl : (z:ℝ)*10^13 ≤ (l.sum:ℝ) := by exact_mod_cast v.1
  have hu : (l.sum:ℝ) + (l.length:ℝ) < ((z:ℝ)+1)*10^13 := by exact_mod_cast v.2
  unfold CenterCheck
  constructor <;> linarith

end HeapBounds.TermCheck
