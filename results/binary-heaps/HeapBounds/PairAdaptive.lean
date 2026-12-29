import HeapBounds.PairLaw
import HeapBounds.AdaptiveJoint

/-! Evaluation of arbitrary continuations on the selected pair.
The two terms of the conditioned distribution retain their respective
joint weights. Neither marginal drawn in isolation has this property. -/
namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

namespace Joint
abbrev Factor := K31 → Part

def win (f : Factor) (x : S31) : Part :=
  (Execute.optionalWin x).run fun t => t.elim (nat 0) f

def lose (g : Factor) (x : S31) : Part :=
  (level31.low true x).run fun z => match z with
    | .inl y => if right31 y then g (asKnown thirtyOne default31 y) else nat 0
    | .inr _ => nat 0

def val (f : Factor) : Pay := fun t => (f t).val

theorem win_eq (f : Factor) (x : S31) : (win f x).val = winner (val f) x := by
  rw [win,Exact.ok,winner]
  apply congrArg (onWinner x).eval
  funext z
  cases z <;> simp [receive,val,Option.elim]

theorem lose_eq (g : Factor) (x : S31) : (lose g x).val = loser (val g) x := by
  rw [lose,Exact.ok,loser]
  apply congrArg (thirtyOne.low true x).out.eval
  funext z
  cases z with
  | inl y => cases h : right31 y <;> simp [taken,gated,h,val]
  | inr p => simp [taken]

def weighted (f g : Factor) : Part :=
  let a := Finite.left.run fun x => win f (.inl x)
  let b := Finite.right.run fun y => lose g (.inl y)
  let v := Finite.rest.run (win f)
  let w := Finite.rest.run (lose g)
  add (mul (mul (nat 2) a) b) (mul (mul (nat 311) v) w)

theorem weighted_eq (f g : Factor) :
    (weighted f g).val = mass (val f) (val g) := by
  simp only [weighted,add_val,mul_val,nat_val,Exact.ok,win_eq,lose_eq]
  push_cast
  rfl

def cost : Products K31 K31 → Part
  | .term f g => weighted f g
  | .sum s t => add (cost s) (cost t)
  | .mix n p s t => mul (ratio 1 n p) (add (cost s) (mul (nat (n-1)) (cost t)))

theorem cost_eq (h : 0 < total) (s : Products K31 K31) :
    (cost s).val = first5.eval (fun t => s.read t.1 t.2) * total := by
  induction s with
  | term f g => exact (weighted_eq f g).trans (product (val f) (val g) h).symm
  | sum s t ih ij =>
    simp only [cost,add_val,ih,ij,Products.read,Dist.add,add_mul]
  | mix n p s t ih ij =>
    simp only [cost,add_val,mul_val,ratio_val,nat_val,ih,ij,Products.read,
      Prob.reciprocal,Prob.combine,Dist.add,Dist.mul,Nat.cast_sub p,Nat.cast_one]
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast p.ne'
    field_simp

def mean (h : 0 < total) {f : K31 → K31 → ℝ} (s : Separate f) :
    Value (first5.eval (fun t => f t.1 t.2)*total) :=
  ⟨cost s.raw,by rw [cost_eq h]; simp only [s.ok]⟩

def initialControl (h : 0 < total) (w : Guard.Word) :
    Value (plainCost (thirtyOne.initial first5 false) w * total) :=
  mean h ((((Profile.words w).d.map Sum.inl).flip.map Sum.inl).flip)

def initialAdaptive (h : 0 < total) (w : Guard.Word) :
    Value (plainCost (thirtyOne.initial first5 true) w * total) := by
  let s := Profile.words w
  let x := mean h ((s.a.flip.map Sum.inl).flip)
  let y := mean h (s.b.flip.map Sum.inl)
  refine (Value.proportion 30 61 (by decide) (by decide) x y).adjust ?_
  let a (t : thirtyOne.Pair) := run5.quote (sideE false t.1 (.inl t.2)) w
  let b (t : thirtyOne.Pair) := run5.quote (sideE true t.2 (.inl t.1)) w
  let p := Prob.ratio 30 61 (by decide)
  change p.combine (first5.eval a * total) (first5.eval b * total) =
    first5.eval (fun t => p.combine (a t) (b t)) * total
  simp only [Prob.combine,Dist.add,Dist.mul]
  ring

end Joint
end
end HeapBounds.Truncation.Concrete.Count.Adaptive
#print axioms HeapBounds.Truncation.Concrete.Count.Adaptive.Joint.initialAdaptive
