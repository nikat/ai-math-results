import HeapBounds.LowQuote

/-!
# Evaluating the single low price on one input pair

The duplicated child in the ordinary term is used only in the expectation
of an additive observable. The output is never treated as two independent
draws from this one child.
-/
namespace HeapBounds.Truncation.Concrete.Count.Low
open Boundary
open Closing (F bottom top)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option Elab.async false

def D (x y : S31) := (unsealed.vacant true (.d x y)).out.eval price
def E (b : Bool) (x : K31) (y : S31) := (unsealed.vacant true (.e b x y)).out.eval price
def twin (x : S31) := D x x
def repeatE (b : Bool) (x : K31) := E b x (.inl x)
def shared (x : K31) := V (.inl x) + 2/61 * F (.inl x)

namespace Pull

def mix (x y : Part) := mul (ratio 1 63 (by decide)) (add x (mul (nat 62) y))

theorem mix_val (x y : Part) : (mix x y).val =
    (Prob.reciprocal 63).combine x.val y.val := by
  simp only [mix,mul_val,ratio_val,add_val,nat_val,Prob.reciprocal,Prob.combine]
  push_cast
  ring

def finish (x : S31) := (bottom.endFee x).part
def due : S31 ⊕ P31 → Part
  | .inl x => finish x
  | .inr p => add (bottom.clearFee true p).part ((level31.clear true p).run finish)

def value (x : S31) := mix
  (add (bottom.highFee true x).part ((level31.high true x).run finish))
  (add (bottom.lowFee true x).part ((level31.low true x).run due))

theorem finish_val (x : S31) : (finish x).val = F x := (bottom.endFee x).valid

theorem due_val (z : S31 ⊕ P31) : (due z).val = Closing.due z := by
  cases z with
  | inl x => exact finish_val x
  | inr p =>
    rw [due,add_val,Value.valid,Exact.ok]
    simp only [finish_val]
    rfl

theorem value_val (x : S31) : (value x).val = V x := by
  let h := thirtyOne.high true x
  let l := thirtyOne.low true x
  change (value x).val = (Prob.reciprocal 63).combine h.fee l.fee + Closing.D x Closing.fixed
  rw [Closing.vacant_mean,Closing.no_debt,add_zero]
  simp only [value,mix_val,add_val,Value.valid,Exact.ok,finish_val,due_val,h,l,Prob.combine]
  ring

def direct (x y : S31) :=
  add (add (value x) (finish y)) (ratio 1 63 (by decide))

def returned (y : S31) : S31 ⊕ P31 → Part
  | .inl x => add (nat 1) (mul (ratio 1 2 (by decide)) (add (direct x y) (direct y x)))
  | .inr p => (Costed.base5.word sealed5 [.L] (owed p y)).part

def ordinary (x : S31) :=
  mix ((level31.high true x).run fun z => direct z x) ((level31.low true x).run (returned x))

theorem direct_val (x y : S31) : (direct x y).val = price (known x y) := by
  rw [directed]
  simp only [direct,add_val,value_val,finish_val,ratio_val]
  push_cast
  rfl

theorem returned_val (y : S31) (z : S31 ⊕ P31) :
    (returned y z).val = price (thirtyOne.returned y z) := by
  cases z with
  | inl x =>
    change (returned y (.inl x)).val = price (loose x y)
    rw [undecided]
    simp only [returned,mul_val,ratio_val,add_val,nat_val,direct_val,directed]
    push_cast
    ring
  | inr p =>
    exact (Costed.base5.word sealed5 [.L] (owed p y)).valid.trans (quote _)

theorem ordinary_val (x : S31) : (ordinary x).val = twin x := by
  simp only [ordinary,mix_val,Exact.ok,direct_val,returned_val]
  rfl

def row (t : Token) := (Finite.outputLaw t).run ordinary

theorem row_value (t : Token) (i j : ℕ) (hp : 0 < j)
    (h : check (row t) i j = true) : (output t).eval twin = (i:ℝ)/j := by
  have e := checked h hp
  simp only [row,Exact.ok,ordinary_val] at e
  exact e

end Pull
end
end HeapBounds.Truncation.Concrete.Count.Low
