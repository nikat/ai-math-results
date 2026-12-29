import HeapBounds.HighProjection

/-!
# Integer checks for high-only words

The two branches are priced using only single-child lotteries.
We place the fixed child's subtraction on the other side of the
equality. Thus every intermediate observation is nonnegative.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary Execute
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

open Closing (F knownF)

def ratioV (i j : ℕ) (h : 0 < j) : Value ((i:ℝ)/j) :=
  ⟨ratio i j h,ratio_val _ _ _⟩

def normalV : ∀ z, Value (normal z)
  | .inl _ => Value.one
  | .inr _ => Value.zero

def regV : Value (residual.eval regular) :=
  Value.mean rest fun x => Value.mean (level31.low true x) normalV

def untouched : Value (residual.eval F) :=
  Value.mean rest Closing.bottom.endFee

def selectedV (n : ℕ) : Value (selectedMean n) :=
  let l : Value (leftSide.eval knownF) := Value.mean left (fun x => Closing.bottom.endFee (.inl x))
  let r : Value (rightSide.eval knownF) := Value.mean right (fun x => Closing.bottom.endFee (.inl x))
  let half : Value ((1:ℝ)/2) := ratioV 1 2 (by decide)
  let a : Value ((30:ℝ)/61) := ratioV 30 61 (by decide)
  let b : Value ((31:ℝ)/61) := ratioV 31 61 (by decide)
  (half.times ((a.times ((leftG n).plus r)).plus (b.times ((rightG n).plus l)))).plus
    (half.times ((rightD n).plus l))

def premium (n : ℕ) :=
  (311/315)*(31/63)*residual.eval regular*(up n Closing.fixed+residual.eval F)

def premiumV (n : ℕ) : Value (premium n) :=
  let a : Value ((311:ℝ)/315) := ratioV 311 315 (by decide)
  let b : Value ((31:ℝ)/63) := ratioV 31 63 (by decide)
  ((a.times b).times regV).times ((upValue n Closing.fixed).plus untouched)

def totalV (n : ℕ) : Value (plainCost law63 (word (n+1)) + premium (n+1)) :=
  let a : Value ((4:ℝ)/315) := ratioV 4 315 (by decide)
  let b : Value ((311:ℝ)/315) := ratioV 311 315 (by decide)
  let c : Value ((31:ℝ)/63) := ratioV 31 63 (by decide)
  let l := (after (n+1)).plus untouched
  let r := (c.times regV).times (before (n+1))
  ((a.times (selectedV (n+1))).plus (b.times (l.plus r))).adjust (by
    rw [ordinary,restMean,premium]
    ring)

def agrees (n i j : ℕ) (h : 0 < j) :=
  let p := (totalV n).part
  let s := ((ratioV i j h).plus (premiumV (n+1))).part
  decide (p.num*s.den = s.num*p.den)

theorem sound {n i j : ℕ} (h : 0 < j) (ok : agrees n i j h = true) :
    plainCost law63 (word (n+1)) = (i:ℝ)/j := by
  let p := totalV n
  let s := (ratioV i j h).plus (premiumV (n+1))
  have e : p.part.val = s.part.val := by
    rw [Part.val,Part.val,div_eq_div_iff (by exact_mod_cast p.part.pos.ne')
      (by exact_mod_cast s.part.pos.ne')]
    exact_mod_cast (of_decide_eq_true ok : p.part.num*s.part.den=s.part.num*p.part.den)
  rw [p.valid,s.valid] at e
  exact add_right_cancel e

end
end HeapBounds.Truncation.Concrete.Count.High

