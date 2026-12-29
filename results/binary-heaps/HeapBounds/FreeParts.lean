import HeapBounds.ScoreRoll
import HeapBounds.EdgePrices
import HeapBounds.SourceProd

/-! Conditional products for the three unexposed sources. The
reverse orientation exchanges the two observations in each summand. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


open ScoreRoll (Kind denom)

def piece (s : Source) (l r : Kind) : Joint :=
  fun a b x y => fold s fun i j =>
    ScoreRoll.table l i a x * ScoreRoll.table r j b y +
      ScoreRoll.table l i b y * ScoreRoll.table r j a x

def table (s : Source) : Joint :=
  fun a b x y => 2*piece s .rightLow .left a b x y + 311*piece s .restLow .rest a b x y

theorem piece_eq (s : Source) (h : unexposed s = true) (l r : Kind) (d e : Dist S31)
    (hl : ScoreRoll.source l = lowBin d) (hr : ScoreRoll.source r = bin e)
    (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (x y : Tag) :
    (piece s l r a b x y : ℝ) = (denom:ℝ)*denom *
      component s d e (advance (Serial.value x) a) (advance (Serial.value y) b) := by
  have hn : isDirected s = false := by cases s <;> first | rfl | contradiction
  have hf (f : S31 → ℝ) : focus s f = f := by cases s <;> first | rfl | contradiction
  rw [piece,fold_eq,component,hn,ite_eq_right (by decide),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ 10 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ 10 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  split
  · push_cast
    rw [ScoreRoll.exact l i a hi' ha,ScoreRoll.exact r j b hj' hb,
      ScoreRoll.exact l i b hi' hb,ScoreRoll.exact r j a hj' ha,hl,hr,hf]
    ring
  · rw [mul_zero]

theorem product (s : Source) (h : unexposed s = true)
    (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (x y : Tag) :
    (table s a b x y : ℝ) = (denom:ℝ) * denom *
      ((projected s).eval (fun t => advance (Serial.value x) a t.1 *
        advance (Serial.value y) b t.2) * weight s) := by
  have ho : s ≠ .oriented := by intro e; subst s; contradiction
  have hs : s ≠ .safe := by intro e; subst s; contradiction
  rw [table,joint s ho hs]
  push_cast
  rw [piece_eq s h .rightLow .left (rightSide.map Sum.inl) (leftSide.map Sum.inl) rfl rfl a b ha hb,
      piece_eq s h .restLow .rest residual residual rfl rfl a b ha hb]
  ring

theorem denom_eq (s : Source) (h : unexposed s = true) :
    (den (table s) : ℝ) = (denom:ℝ) * denom * weight s := by
  rw [den,product s h 0 0 (by decide) (by decide)]
  simp [advance,Serial.value,Dist.const]

theorem valid (s : Source) (h : unexposed s = true) : Valid s (table s) := by
  rw [Valid,ite_eq_left h]
  intro i j hi hj x y
  rw [mass,ite_eq_right (by decide),product s h _ _ hi hj,denom_eq s h,
    Nat.zero_add,Nat.zero_add]
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.Free.valid
