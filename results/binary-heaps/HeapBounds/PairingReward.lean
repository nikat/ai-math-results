import HeapBounds.PairingExpose

/-! Expected corrections before drawing the direction of the
winning child. All terms are conditional on the two input rows. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}
open Upper Upper.Wake
namespace Exposure
variable {l : Upper.Layout a} (D : Turn l)

def Opens (X : Concrete.Dist a.S) (U : Concrete.Dist a.Known) :=
  ∀ f, X.eval (fun x => (D.action x).out.eval f) = U.eval (fun i => f (.inl i))

def Known (Y : Concrete.Dist a.S) (V : Concrete.Dist a.Known) :=
  ∀ f, Y.eval f = V.eval (fun i => f (.inl i))

def Vacant (Y : Concrete.Dist a.S) :=
  ∀ f, Y.eval f = Y.eval (fun x => match x with | .inl _ => 0 | .inr _ => f x)

variable {D} {X Y : Concrete.Dist a.S} {U V : Concrete.Dist a.Known}

theorem extra (h : Opens D X U) (t : Known (a:=a) Y V)
    (b : a.Pair → Bool) (f : a.Pair → ℝ) [Fintype a.S] :
    X.eval (fun x => Y.eval (D.extra b f x)) =
      (U.prod V).eval (fun i => Dist.indicator b i * f i) := by
  have g : (fun x => Y.eval (D.extra b f x)) =
      (fun x => (D.action x).out.eval (fun y => Y.eval (bonus a b f y))) :=
    funext fun x => Transition.reverse Y (D.action x).out (fun y z => bonus a b f z y)
  rw [g,h]
  apply congrArg U.eval
  funext i
  rw [t]
  apply congrArg V.eval
  funext j
  simp only [bonus,Dist.indicator,ite_mul,one_mul,zero_mul]

theorem reward (h : Opens D X U) (t : Known (a:=a) Y V) (u : Vacant (a:=a) X)
    (b : a.Pair → Bool) (f : a.Pair → ℝ) [Fintype a.S] :
    Y.eval (fun y => X.eval (D.reward b f y)) =
      1/2 * (U.prod V).eval (fun i => Dist.indicator b i * f i) := by
  have z (y : a.S) : X.eval (D.extra b f y) = 0 := by
    rw [u]
    conv_rhs => rw [← X.const 0]
    apply congrArg X.eval
    funext x
    cases x with
    | inl i => rfl
    | inr j =>
      have e (v : a.S) : bonus a b f v (.inr j) = 0 := by cases v <;> rfl
      simp only [Turn.extra,e,Dist.const]
  have eq := extra h t b f
  rw [Transition.reverse X Y (D.extra b f)] at eq
  have aa : Prob.half.val = 1/2 := by norm_num [Prob.half,Prob.reciprocal]
  unfold Turn.reward
  simp only [Prob.combine,aa,Dist.add,Dist.mul,z,mul_zero,zero_add]
  rw [eq]
  ring

end Exposure
end
end HeapBounds.Inventory.Pairing
