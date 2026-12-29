import HeapBounds.VisitExpansion
import HeapBounds.Prices31

/-!
# Concrete populations at the word boundary

All laws are built from fair orientations, rank-slot probabilities,
the matching census and conditioning on marks. The product of two
specified marginals is used when only their separate prices enter.
At the first visit to a 63-key group we preserve both children
within the same draw.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section

namespace Dist
variable {S T : Type}

def prod (d : Dist S) (e : Dist T) := d.bind (fun x => e.map (Prod.mk x))

def fair (x y : S) := mix Prob.half (point x) (point y)

def indicator (P : S → Bool) (x : S) : ℝ := if P x then 1 else 0

def probability (d : Dist S) (P : S → Bool) := d.eval (indicator P)

theorem conditioned_bounds (d : Dist S) (P : S → Bool) (hp : 0 < d.probability P)
    (f : S → ℝ) {a b : ℝ} (h : ∀ x, f x ∈ Set.Icc a b) :
    d.eval (fun x => indicator P x * f x) / d.probability P ∈ Set.Icc a b := by
  have hf := d.bounds h
  have ab := hf.1.trans hf.2
  have lo : ∀ x, indicator P x*f x - a*indicator P x ∈ Set.Icc (0:ℝ) (b-a) := by
    intro x
    unfold indicator
    have := h x
    split <;> simp only [Set.mem_Icc,one_mul,mul_one,zero_mul,mul_zero] at * <;>
      constructor <;> linarith
  have hi : ∀ x, b*indicator P x - indicator P x*f x ∈ Set.Icc (0:ℝ) (b-a) := by
    intro x
    unfold indicator
    have := h x
    split <;> simp only [Set.mem_Icc,one_mul,mul_one,zero_mul,mul_zero] at * <;>
      constructor <;> linarith
  have l := (d.bounds lo).1
  have u := (d.bounds hi).1
  rw [d.sub,d.mul a,sub_nonneg] at l
  rw [d.sub,d.mul b,sub_nonneg] at u
  exact ⟨(le_div_iff₀ hp).mpr l,(div_le_iff₀ hp).mpr u⟩

/-- A zero probability event keeps the original law. The positive
case is an exact normalized restriction. -/
def given (d : Dist S) (P : S → Bool) : Dist S :=
  if hp : 0 < d.probability P then
    { eval := fun f => d.eval (fun x => indicator P x * f x) / d.probability P
      bounds := fun h => d.conditioned_bounds P hp _ h
      sub := by intro f g; simp only [mul_sub,d.sub,sub_div]
      mul := by
        intro r f
        simp only [mul_left_comm (indicator P _) r,d.mul r,mul_div_assoc] }
  else d

def choose (d : Dist (Option T)) (fallback : T) : Dist T :=
  (d.given Option.isSome).map (fun z => z.getD fallback)

theorem given_eval (d : Dist S) (P : S → Bool) (hp : 0 < d.probability P)
    (f : S → ℝ) :
    (d.given P).eval f * d.probability P = d.eval (fun x => indicator P x * f x) := by
  rw [given,dite_eq_left hp]
  exact div_mul_cancel₀ _ hp.ne'

end Dist

namespace Boundary

open HeapBounds.Inventory.Lower.ThirtyOne (combine)
open HeapBounds.Inventory.Lower.Fifteen.Allocation (ready_law)

inductive Token
  | held (code : ℕ)
  | mixed
  | same

/-- The held classes take 17992 of the 88008 units of code 18.
There are 70016 mixed pairs, leaving 4984 pairs within code 13.
All counts are relative to 315000 outputs. -/
def token : Dist Token :=
  Dist.mix (Prob.ratio 4004 315000 (by decide)) (Dist.point (.held 0)) <|
  Dist.mix (Prob.ratio 3996 310996 (by decide)) (Dist.point (.held 1)) <|
  Dist.mix (Prob.ratio 16016 307000 (by decide)) (Dist.point (.held 2)) <|
  Dist.mix (Prob.ratio 43988 290984 (by decide)) (Dist.point (.held 3)) <|
  Dist.mix (Prob.ratio 7992 246996 (by decide)) (Dist.point (.held 4)) <|
  Dist.mix (Prob.ratio 4000 239004 (by decide)) (Dist.point (.held 6)) <|
  Dist.mix (Prob.ratio 28004 235004 (by decide)) (Dist.point (.held 8)) <|
  Dist.mix (Prob.ratio 16000 207000 (by decide)) (Dist.point (.held 9)) <|
  Dist.mix (Prob.ratio 17992 191000 (by decide)) (Dist.point (.held 18)) <|
  Dist.mix (Prob.ratio 56008 173008 (by decide)) (Dist.point (.held 19)) <|
  Dist.mix (Prob.ratio 16000 117000 (by decide)) (Dist.point (.held 24)) <|
  Dist.mix (Prob.ratio 2002 101000 (by decide)) (Dist.point (.held 25)) <|
  Dist.mix (Prob.ratio 9998 98998 (by decide)) (Dist.point (.held 28)) <|
  Dist.mix (Prob.ratio 1998 89000 (by decide)) (Dist.point (.held 30)) <|
  Dist.mix (Prob.ratio 2000 87002 (by decide)) (Dist.point (.held 31)) <|
  Dist.mix (Prob.ratio 6002 85002 (by decide)) (Dist.point (.held 33)) <|
  Dist.mix (Prob.ratio 4000 79000 (by decide)) (Dist.point (.held 34)) <|
  Dist.mix (Prob.ratio 70016 75000 (by decide)) (Dist.point .mixed) <|
  Dist.point .same

set_option maxHeartbeats 4000000 in
theorem token_eval (f : Token → ℝ) :
    token.eval f = combine (fun i => f (.held i)) (f .mixed) (f .same) := by
  norm_num [token,Dist.mix,Dist.point,Prob.ratio,Prob.combine,combine,ready_law]
  ring

def u : triple.S := .inr ()
def d : triple.S := .inl ()

def sevenOf : ℕ → seven.S
  | 0 => triple.dir d u
  | 1 => triple.dir d d
  | 2 => triple.unknown u u
  | 3 => triple.unknown u d
  | _ => triple.unknown d d

def code (j : ℕ) : fifteen.S :=
  let x := sevenOf (j%25/5)
  let y := sevenOf (j%5)
  if j < 25 then seven.unknown x y else seven.dir x y

def held : fifteen.Known := Level.Directed.d (a := seven) (sevenOf 2) (sevenOf 2)

def fill31 (z : fifteen.Directed) := (thirtyOne.vacant true z).out

/-- First root wins. The incoming key is in the highest slot once
in thirty. The lower branch leaves the winner's direction unexposed. -/
def onT (other : fifteen.S) : Dist thirtyOne.S :=
  Dist.mix (Prob.reciprocal 30)
    ((fifteen.J false held).out.bind fun x => fill31 (.e false x other))
    ((fifteen.K false held).out.bind fun x => fill31 (.d x other))

def onU (openGroup : fifteen.Known) (other : fifteen.S) (delay : Bool) : Dist thirtyOne.S :=
  let hi := (fifteen.J delay openGroup).out
  let lo := (fifteen.K delay openGroup).out
  Dist.mix (Prob.reciprocal 30)
    (hi.bind fun x => fill31 (.e true x other))
    (Dist.mix (Prob.reciprocal 15)
      (hi.bind fun x => fill31 (.d other (.inl x)))
      (lo.bind fun x => fill31 (.d other x)))

def orientation (j k : ℕ) : Dist thirtyOne.S :=
  let v : seven.Directed := .d (sevenOf j) (sevenOf k)
  if j = 2 then onU held (.inl v) true else onU v (.inl held) (j == 3)

def heldOutput (c : ℕ) : Dist thirtyOne.S :=
  let i := c%25/5
  let j := c%5
  let right := if c = 18 then onU held (code c) true
    else if c < 25 then Dist.mix Prob.half (orientation i j) (orientation j i)
    else orientation i j
  Dist.mix (Prob.ratio 14 29 (by decide)) (onT (code c)) right

def normalPair (i j : ℕ) : Dist thirtyOne.S :=
  Dist.mix Prob.half (fill31 (.d (code i) (code j))) (fill31 (.d (code j) (code i)))

def output : Token → Dist thirtyOne.S
  | .held c => heldOutput c
  | .mixed => normalPair 13 18
  | .same => normalPair 13 13

def law31 := token.bind output

theorem law31_eval (f : thirtyOne.S → ℝ) :
    law31.eval f = combine (fun c => (heldOutput c).eval f)
      ((normalPair 13 18).eval f) ((normalPair 13 13).eval f) :=
  token_eval (fun t => (output t).eval f)

def uu (t : seven.S) : Bool :=
  match (t : triple.Next) with
  | .inr (.u (.inr _) (.inr _)) => true
  | _ => false

def left31 : fifteen.Next → Bool
  | .inl (.d (.inr (.u x y)) _) => uu x && uu y
  | _ => false

def r7 : triple.Next → Bool
  | .inl (.d (.inl _) _) => true
  | _ => false

def r15 : seven.Directed → Bool
  | .d x _ => r7 x
  | _ => false

def right31 : fifteen.Next → Bool
  | .inl (.d (.inl t) _) => r15 t
  | .inl (.e _ t _) => r15 t
  | _ => false

def asKnown {n v c p : ℕ} (a : Level n v c p) (fallback : a.Known) :
    a.S → a.Known
  | .inl x => x
  | .inr _ => fallback

def default31 : fifteen.Directed := .d (code 12) (code 12)

def leftSide := (law31.given left31).map (asKnown thirtyOne default31)
def rightSide := (law31.given right31).map (asKnown thirtyOne default31)

def residual :=
  Dist.mix (Prob.ratio 2 9641 (by decide)) (law31.given left31)
    (law31.given fun x => !(left31 x || right31 x))

def selected (t : thirtyOne.Pair) : Dist layer5.S :=
  Dist.mix Prob.half
    ((thirtyOne.form (Dist.point t) true).out)
    ((unsealed.vacant true (.d (.inl t.2) (.inl t.1))).out)

def law63 : Dist layer5.S :=
  Dist.mix (Prob.ratio 4 315 (by decide)) ((leftSide.prod rightSide).bind selected)
    ((residual.prod residual).bind fun t => (unsealed.vacant true (.d t.1 t.2)).out)

end Boundary

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Boundary.token_eval
#print axioms HeapBounds.Truncation.Concrete.Boundary.law31_eval
#print axioms HeapBounds.Truncation.Concrete.Boundary.law63
