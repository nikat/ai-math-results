import HeapBounds.HighPrice

/-! High continuations at size 63 can be priced by one 31-key
transition followed by the corresponding high charges on that child.
The two-child orientation is averaged before recursive evaluation. -/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option Elab.async false

namespace Pull

def high (n : ℕ) (x : thirtyOne.S) : Part :=
  add (nat n) (upValue n x).part

def ordinary (n : ℕ) (x : thirtyOne.S) : Part :=
  let a := add (upValue (n+1) x).part (Closing.bottom.endFee x).part
  let b := (upValue (n+1) Closing.fixed).part
  add (nat (n+2)) (mul (ratio 1 2 (by decide)) (add a b))

def returned (n : ℕ) : thirtyOne.S ⊕ thirtyOne.Pending → Part
  | .inl x => ordinary n x
  | .inr p => (Costed.base5.word sealed5 (word (n+1)) (wait p Closing.fixed)).part

def directed (n : ℕ) (x : thirtyOne.S) : Part :=
  let h := (level31.high true x).run (high (n+1))
  let l := (level31.low true x).run (returned n)
  mul (ratio 1 63 (by decide)) (add h (mul (nat 62) l))

def single (n : ℕ) (x : thirtyOne.S) : Part :=
  let a := mul (ratio 32 63 (by decide)) (Closing.bottom.endFee x).part
  let b := mul (ratio 31 63 (by decide)) (upValue (n+1) x).part
  add (directed n x) (add a b)

def row (n : ℕ) (t : Token) := (Finite.outputLaw t).run (single n)

theorem high_val (n : ℕ) (x : thirtyOne.S) :
    (high n x).val = price n (dir x Closing.fixed) := by
  rw [high,add_val,nat_val,Value.valid,price_dir,Closing.no_debt,add_zero]

theorem returned_val (n : ℕ) (z : thirtyOne.S ⊕ thirtyOne.Pending) :
    (returned n z).val = price (n+1) (thirtyOne.returned Closing.fixed z) := by
  cases z with
  | inl x =>
    change (ordinary n x).val = price (n+1) (both x Closing.fixed)
    simp only [ordinary,add_val,mul_val,nat_val,ratio_val,Value.valid,
      price_both,Closing.no_debt]
    unfold Closing.F
    push_cast
    ring
  | inr p => exact (Costed.base5.word sealed5 (word (n+1)) (wait p Closing.fixed)).valid

theorem directed_val (n : ℕ) (x : thirtyOne.S) :
    (directed n x).val = D (n+1) x Closing.fixed := by
  simp only [directed,add_val,mul_val,ratio_val,nat_val,Exact.ok,high_val,returned_val]
  let h := (thirtyOne.high true x).out.eval (fun z => price (n+1) (dir z Closing.fixed))
  let l := (thirtyOne.low true x).out.eval (fun z => price (n+1) (thirtyOne.returned Closing.fixed z))
  change ((1:ℕ):ℝ)/(63:ℕ)*(h+(62:ℕ)*l) = (Prob.reciprocal 63).combine h l
  simp only [Prob.reciprocal,Prob.combine]
  push_cast
  ring

theorem single_val (n : ℕ) (x : thirtyOne.S) :
    (single n x).val = projection (n+1) x := by
  simp only [single,add_val,mul_val,ratio_val,Value.valid,directed_val,projection,Closing.F]
  push_cast
  ring

theorem row_value (n : ℕ) (t : Token) (i j : ℕ) (hp : 0 < j)
    (h : check (row n t) i j = true) :
    (output t).eval (projection (n+1)) = (i:ℝ)/j := by
  have e := checked h hp
  simp only [row,Exact.ok,single_val] at e
  exact e

end Pull
end
end HeapBounds.Truncation.Concrete.Count.High
