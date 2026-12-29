import HeapBounds.Descent

/-!
# Prices of ordered and unordered pairs of equal subheaps

The two coordinates are kept together up to the linear projection.
Resolving an unknown direction gives each marginal the same mixture.
-/
namespace HeapBounds.Truncation.Concrete
open Guard Guard.Law Guard.Letter Guard.Mark
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Level
variable {n v c p : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending)

def joint (x y : Dist a.S) : Dist a.Next :=
  (x.prod y).map (fun z => a.unknown z.1 z.2)

def directedPrice (d : Dist a.Directed) : Price :=
  (a.joined ne).totalPrice (d.map Sum.inl)

def G (d : Dist a.S) : Price := (a.machine ne).totalPrice d

theorem based (x y : Dist a.S) (t : Mark) (w : Guard.Word) :
    (x.prod y).eval (fun z => cost n w t (a.pay ne z.1) (a.pay ne z.2)) =
      cost n w t (a.G ne x) (a.G ne y) := by
  rw [average_cost]
  have f : (fun u => (x.prod y).eval fun z => a.pay ne z.1 u) = a.G ne x := by
    funext u
    exact Boundary.product_left _ _ (fun z => a.pay ne z u)
  have g : (fun u => (x.prod y).eval fun z => a.pay ne z.2 u) = a.G ne y := by
    funext u
    exact Boundary.product_right _ _ (fun z => a.pay ne z u)
  rw [f,g]

theorem joint_price (hn : 1 < n) (x y : Dist a.S) :
    (a.joined ne).totalPrice (a.joint x y) =
      fun w => cost n w U (a.G ne x) (a.G ne y) := by
  funext w
  rw [Machine.totalPrice,close_project a ne hn]
  exact a.based ne x y _ w


theorem fair_average {S : Type} (x y : Dist S) (f g : S → Price) (w : Guard.Word) (t : Mark) :
    (x.prod y).eval (fun z => Prob.half.combine (cost n w t (f z.1) (g z.2))
      (cost n w t (f z.2) (g z.1))) =
    cost n w t (fun u => (Dist.mix Prob.half x y).eval (fun z => f z u))
      (fun u => (Dist.mix Prob.half x y).eval (fun z => g z u)) := by
  have cl (j : S → Price) (u : Guard.Word) :
      (x.prod y).eval (fun z => j z.1 u) = x.eval (fun z => j z u) :=
    Boundary.product_left x y (fun z => j z u)
  have cr (j : S → Price) (u : Guard.Word) :
      (x.prod y).eval (fun z => j z.2 u) = y.eval (fun z => j z u) :=
    Boundary.product_right x y (fun z => j z u)
  simp only [Prob.combine,Dist.add,Dist.mul,average_cost,cl f,cr f,cl g,cr g]
  have e := average_cost (Dist.mix Prob.half (Dist.point false) (Dist.point true)) (n := n)
    w t (fun b u => (if b then y else x).eval (fun z => f z u))
      (fun b u => (if b then x else y).eval (fun z => g z u))
  simp only [Dist.mix,Dist.point,Prob.combine,ite_true,Bool.false_eq_true,ite_false] at e
  rw [e]
  have swap (u : Guard.Word) :
      Prob.half.val * y.eval (fun z => g z u) + (1-Prob.half.val)*x.eval (fun z => g z u) =
        (Dist.mix Prob.half x y).eval (fun z => g z u) := by
    simp only [Dist.mix,Prob.half,Prob.reciprocal,Prob.combine]
    push_cast
    ring
  rw [funext swap]
  rfl

theorem high_price (hn : 1 < n) (x y : Dist a.S) :
    (a.joined ne).totalPrice ((a.joint x y).bind
      (fun z => (((a.joined ne).run true z)).out)) =
      fun w => cost n w (D false)
        ((a.machine ne).totalPrice ((a.machine ne).following (Dist.mix Prob.half x y) .H))
        (a.G ne (Dist.mix Prob.half x y)) := by
  funext w
  rw [Machine.totalPrice,close_project a ne hn]
  let sx (i : a.S) := (a.high true i).out
  let u₁ (z : a.S × a.S) := (sx z.1).eval (fun r => cost n w (D false) (a.pay ne r) (a.pay ne z.2))
  let u₂ (z : a.S × a.S) := (sx z.2).eval (fun r => cost n w (D false) (a.pay ne r) (a.pay ne z.1))
  change (x.prod y).eval (fun z => Prob.half.combine (u₁ z) (u₂ z)) = _
  have h₁ (z : a.S × a.S) : u₁ z = cost n w (D false) (a.G ne (sx z.1)) (a.pay ne z.2) := by
    unfold u₁
    rw [average_cost]
    simp only [Dist.const]
    rfl
  have h₂ (z : a.S × a.S) : u₂ z = cost n w (D false) (a.G ne (sx z.2)) (a.pay ne z.1) := by
    unfold u₂
    rw [average_cost]
    simp only [Dist.const]
    rfl
  simp only [h₁,h₂]
  exact fair_average x y (fun i => a.G ne (sx i)) (a.pay ne) w _

theorem joint_mean (hn : 1 < n) (x y : Dist a.S) :
    (a.joined ne).totalPrice (a.joint x y) =
      fun w => cost n w U (a.G ne (Dist.mix Prob.half x y)) (a.G ne (Dist.mix Prob.half x y)) := by
  rw [a.joint_price ne hn]
  funext w
  refine (a.based ne x y U w).symm.trans (Eq.trans ?_
    (fair_average x y (a.pay ne) (a.pay ne) w U))
  apply congrArg (x.prod y).eval
  funext z
  rw [← (symmetric n w (a.pay ne z.1) (a.pay ne z.2)).1]
  unfold Prob.combine
  ring

theorem choose_both (x y : Dist a.S) (fallback : a.Directed) (f : a.Directed → ℝ) :
    (a.oriented (a.joint x y) fallback).eval f =
      (x.prod y).eval (fun z => Prob.half.combine
        (f (.d z.1 z.2)) (f (.d z.2 z.1))) := by
  let d := (a.joint x y).bind a.exposed
  have obs (g : Option a.Directed → ℝ) : d.eval g =
      (x.prod y).eval (fun z => Prob.half.combine
        (g (some (.d z.1 z.2))) (g (some (.d z.2 z.1)))) := rfl
  have one : d.probability Option.isSome = 1 := by
    rw [Dist.probability,obs]
    have eq : Prob.half.combine 1 1 = 1 := by unfold Prob.combine; ring
    change (x.prod y).eval (fun _ => Prob.half.combine 1 1) = 1
    rw [Dist.const,eq]
  have h := d.given_eval Option.isSome (by rw [one]; norm_num)
    (fun z => f (z.getD fallback))
  rw [one,mul_one,obs] at h
  simp only [Option.getD_some,Dist.indicator,Option.isSome_some,ite_true,one_mul] at h
  exact h

theorem oriented_price (hn : 1 < n) (x y : Dist a.S) (fallback : a.Directed) :
    a.directedPrice ne (a.oriented (a.joint x y) fallback) =
      fun w => cost n w (D false) (a.G ne (Dist.mix Prob.half x y)) (a.G ne (Dist.mix Prob.half x y)) := by
  funext w
  rw [directedPrice,Machine.totalPrice,a.close_project ne hn]
  change (a.oriented (a.joint x y) fallback).eval (fun j => a.predict ne w (.inl j)) = _
  rw [choose_both]
  exact fair_average x y (a.pay ne) (a.pay ne) w _

theorem high_restore (x y : Dist a.S) (fallback : a.Directed) :
    a.directedPrice ne
      (((a.joint x y).bind (fun z => ((a.joined ne).run true z).out)).map
        (Boundary.asKnown (a.upper ne) fallback)) =
    (a.joined ne).totalPrice ((a.joint x y).bind (fun z => ((a.joined ne).run true z).out)) :=
  rfl

theorem right_price (hn : 1 < n) (d : Dist a.S) :
    a.directedPrice ne (a.rightPool d) =
      fun w => cost n w (D false) (a.G ne ((a.machine ne).following d .H)) (a.G ne d) := by
  funext w
  rw [directedPrice,Machine.totalPrice,a.close_project ne hn]
  exact a.based ne ((a.machine ne).following d .H) d _ w

end Level
end
end HeapBounds.Truncation.Concrete
