import HeapBounds.PairVisit
import HeapBounds.FrequencyWeights

/-! A price for every ordinary word, with separate draws from the
left, right and residual populations. The product of the two marginal
means is used only after the fixed class has been specified. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Value

def proportion {a b : ℝ} (n m : ℕ) (h : n ≤ m) (p : 0 < m)
    (x : Value a) (y : Value b) : Value ((Prob.ratio n m h).combine a b) := by
  refine ⟨mul (ratio 1 m p) (add (mul (nat n) x.part) (mul (nat (m-n)) y.part)),?_⟩
  simp only [mul_val,add_val,ratio_val,nat_val,x.valid,y.valid,
    Nat.cast_sub h,Prob.ratio,Prob.combine]
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp
  ring
end Value

namespace Finite

def filtered (p : thirtyOne.S → Bool) (n m : ℕ)
    (h : law31.probability p = (n:ℝ)/m) (hn : 0 < n) (hm : 0 < m) :
    Exact (law31.given p) where
  run f := mul (ratio m n hn) (all31.run fun t => if p t then f t else nat 0)
  exchange := (all31.restrict p).exchange
  ok f := by
    have pos : 0 < law31.probability p := by rw [h]; positivity
    rw [mul_val,ratio_val,all31.ok,div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast hn.ne')]
    have hx : law31.eval (fun t => (if p t then f t else nat 0).val) =
        (law31.given p).eval (fun t => (f t).val) * ((n:ℝ)/m) := by
      rw [← h,Dist.given_eval _ _ pos]
      apply congrArg law31.eval
      funext t
      cases he : p t <;> simp [Dist.indicator,he]
    rw [hx]
    have ne : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

def left : Exact leftSide :=
  (filtered left31 64 9765 left_probability (by decide) (by decide)).map (asKnown thirtyOne default31)

def right : Exact rightSide :=
  (filtered right31 2 315 right_probability (by decide) (by decide)).map (asKnown thirtyOne default31)

def rest : Exact residual where
  run f := mul (ratio 315 311 (by decide)) (all31.run fun x =>
    if right31 x then nat 0 else mul (share x) (f x))
  exchange := Execute.rest.exchange
  ok f := by
    rw [mul_val,ratio_val,all31.ok]
    have h (x : thirtyOne.S) :
        (if right31 x then nat 0 else mul (share x) (f x)).val = (share x).val*(f x).val := by
      cases he : right31 x <;> simp [share,he]
    rw [congrArg law31.eval (funext h),residual_law (fun x => (f x).val)]
    push_cast
    ring
end Finite

namespace Profile
variable {f : layer5.S → ℝ}

def chosen (s : Profile f) :
    Value (((leftSide.prod rightSide).bind selected).eval f) := by
  let A := s.first.flip.map (fun y : K31 => (Sum.inl y : S31))
  let B := s.second.flip.map (fun x : K31 => (Sum.inl x : S31))
  let D := (s.ordinary.map (fun y : K31 => (Sum.inl y : S31))).flip.map
    (fun x : K31 => (Sum.inl x : S31))
  let a := A.flip.mean Finite.left Finite.right
  let b := B.mean Finite.left Finite.right
  let d := D.mean Finite.left Finite.right
  refine ((Value.proportion 30 61 (by decide) (by decide) a b).fair d).adjust ?_
  let X (x y : K31) := (unsealed.vacant true (.e false x (.inl y))).out.eval f
  let Y (x y : K31) := (unsealed.vacant true (.e true y (.inl x))).out.eval f
  let Z (x y : K31) := (unsealed.vacant true (.d (.inl y) (.inl x))).out.eval f
  let p := Prob.ratio 30 61 (by decide)
  change Prob.half.combine (p.combine
    (leftSide.eval fun x => rightSide.eval (X x))
    (leftSide.eval fun x => rightSide.eval (Y x)))
    (leftSide.eval fun x => rightSide.eval (Z x)) =
      leftSide.eval (fun x => rightSide.eval fun y =>
        Prob.half.combine (p.combine (X x y) (Y x y)) (Z x y))
  simp only [Prob.combine,Dist.add,Dist.mul]

def average (s : Profile f) : Value (law63.eval f) :=
  Value.proportion 4 315 (by decide) (by decide) s.chosen
    (s.ordinary.mean Finite.rest Finite.rest)

def quote (w : Guard.Word) : Value (plainCost law63 w) :=
  (words w).average

theorem checked_price (w : Guard.Word) (i j : ℕ) (hp : 0 < j)
    (h : check (quote w).part i j = true) : plainCost law63 w = (i:ℝ)/j :=
  (quote w).valid.symm.trans (checked h hp)

end Profile
end
end HeapBounds.Truncation.Concrete.Count

#print axioms HeapBounds.Truncation.Concrete.Count.Profile.checked_price
