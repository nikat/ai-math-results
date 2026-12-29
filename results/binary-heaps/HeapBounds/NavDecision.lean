import HeapBounds.NavPolicy

/-! The control price of a visit already includes the winner's
orientation. This algebra keeps the activation probability in the
guard correction, including on rejected branches. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}


def bonus (a : Level n v h p) (accept : a.Pair → Bool) (g : a.Pair → ℝ) : a.S → a.S → ℝ
  | .inl x,.inl y => if accept (x,y) then g (x,y) else 0
  | _,_ => 0

def delta (a : Level n v h p) (f : a.Directed → ℝ) (t : a.Pair) :=
  1 + (a.choice true t).eval f - (a.choice false t).eval f

theorem offer_price (a : Level n v h p) (b : a.Pair → Bool) (x y : a.S)
    (f : a.Directed → ℝ) :
    (offer a b x y).price f = f (.d x y) + bonus a b (delta a f) x y := by
  cases x with
  | inr u => cases y <;> change 0 + _ = _ + 0 <;> rw [zero_add,add_zero] <;> rfl
  | inl x =>
    cases y with
    | inr y =>
      change 0 + _ = _ + 0
      rw [zero_add,add_zero]; rfl
    | inl y =>
      change (Level.bit (b (x,y)):ℝ) + (a.choice (b (x,y)) (x,y)).eval f =
        _ + (if b (x,y) then _ else _)
      cases b (x,y) <;> simp [Level.bit,delta,Level.choice,Dist.point]

namespace Turn
variable (D : Turn l)

def stable (x : a.S) (f : a.S → ℝ) := (D.action x).price f = f x

variable {D : Turn l} {x : a.S} {f g : a.S → ℝ}

theorem stable.add (q : D.stable x f) (r : ℝ) : D.stable x (fun y => f y + r) := by
  unfold stable Step.price at *
  rw [Dist.add,Dist.const,← add_assoc,q]

theorem stable.mix (q : D.stable x f) (u : D.stable x g) (p : Prob) :
    D.stable x (fun y => p.combine (f y) (g y)) := by
  unfold stable Step.price at *
  simp only [Prob.combine,Dist.add,Dist.mul]
  rw [← q,← u]
  ring

variable (D : Turn l) (accept : a.Pair → Bool)

def extra (g : a.Pair → ℝ) (x y : a.S) :=
  (D.action x).out.eval (fun z => bonus a accept g z y)

def reward (g : a.Pair → ℝ) (x y : a.S) :=
  Prob.half.combine (D.extra accept g x y) (D.extra accept g y x)

theorem follow_price (x y : a.S) (f : a.Directed → ℝ)
    (h : D.stable x (fun z => f (.d z y))) :
    (D.follow accept x y).price f = f (.d x y) + D.extra accept (delta a f) x y := by
  rw [follow,Step.bind_price]
  simp only [offer_price]
  unfold stable Step.price at h
  rw [Step.price,Dist.add,← add_assoc,h]
  rfl

theorem select_price (x y : a.S) (f : a.Next → ℝ)
    (h : ∀ u v, D.stable u (fun z => f (a.dir z v))) :
    (D.select accept x y).price f =
    (Prob.half.combine (f (a.dir x y)) (f (a.dir y x)) + 1) +
      D.reward accept (delta a (fun z => f (.inl z))) x y := by
  rw [select,Step.tests_price,Step.map_price,Step.mix_price,Nat.cast_one,
    D.follow_price accept x y _ (h x y),D.follow_price accept y x _ (h y x)]
  unfold reward Prob.combine Level.dir
  ring

end Turn
end Wake
end
end HeapBounds.Upper
