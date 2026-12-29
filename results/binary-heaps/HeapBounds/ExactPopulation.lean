import HeapBounds.ExactFee
import HeapBounds.FrequencyLaw
import HeapBounds.Concrete

/-!
# Rational evaluation of the boundary laws

Nonnegative fractions represent both probabilities and prices.
Conditioning uses the actual probability computed by the lottery.
The zero branch agrees with Dist.given even on empty filters.
-/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace Exact
variable {S T : Type} {d : Dist S} {e : Dist T}

def cross (x : Exact d) (y : Exact e) : Exact (d.prod e) :=
  x.bind (fun s => y.map (Prod.mk s))

def massAt (x : Exact d) (p : S → Bool) := x.run fun t => if p t then nat 1 else nat 0

theorem mass_eq (x : Exact d) (p : S → Bool) :
    (massAt x p).val = d.probability p := by
  rw [massAt,x.ok]
  apply congrArg d.eval
  funext z
  cases h : p z <;> simp [Dist.indicator,h]

theorem restrict_exchange (x : Exact d) (p : S → Bool) (q : Dist T) (f : S → T → ℝ) :
    (d.given p).eval (fun s => q.eval (f s)) =
    q.eval (fun t => (d.given p).eval (fun s => f s t)) := by
  by_cases h : 0 < d.probability p
  · apply mul_left_cancel₀ h.ne'
    have g (u : S → ℝ) : d.probability p * (d.given p).eval u =
        d.eval (fun s => Dist.indicator p s * u s) := by
      rw [mul_comm,Dist.given_eval d p h]
    rw [g,← q.mul]
    simp only [g]
    rw [← x.exchange q (fun s t => Dist.indicator p s * f s t)]
    simp only [Dist.mul]
  · rw [Dist.given,dite_eq_right h]
    exact x.exchange _ _

def restrict (x : Exact d) (p : S → Bool) : Exact (d.given p) := by
  let y := massAt x p
  have iff : 0 < d.probability p ↔ 0 < y.num := by
    rw [← mass_eq]
    change 0 < (y.num:ℝ)/y.den ↔ _
    rw [lt_div_iff₀ (by exact_mod_cast y.pos),zero_mul]
    exact Nat.cast_pos
  by_cases h : 0 < y.num
  · let inv := ratio y.den y.num h
    refine ⟨fun f => mul (x.run fun t => if p t then f t else nat 0) inv, ?_,x.restrict_exchange p⟩
    intro f
    have hi : inv.val = (d.probability p)⁻¹ := by
      rw [← mass_eq]
      exact (inv_div (y.num:ℝ) (y.den:ℝ)).symm
    rw [mul_val,hi,x.ok,← div_eq_mul_inv,div_eq_iff (iff.mpr h).ne',
      Dist.given_eval d p (iff.mpr h)]
    apply congrArg d.eval
    funext z
    cases hz : p z <;> simp [Dist.indicator,hz]
  · refine ⟨x.run,?_,x.restrict_exchange p⟩
    intro f
    rw [x.ok,Dist.given,dite_eq_right (mt iff.mp h)]

def choose {a : Dist (Option T)} (x : Exact a) (fallback : T) : Exact (a.choose fallback) :=
  (x.restrict Option.isSome).map (fun z => z.getD fallback)
end Exact

namespace Execute
open Exact

def left : Exact leftSide := (all31.restrict left31).map (asKnown thirtyOne default31)
def right : Exact rightSide := (all31.restrict right31).map (asKnown thirtyOne default31)

def rest : Exact residual :=
  mix 2 9641 (by decide) (by decide) (all31.restrict left31)
    (all31.restrict fun x => !(left31 x || right31 x))

def order (b : Bool) (t : thirtyOne.Pair) : Exact (thirtyOne.choice b t) := by
  cases b
  · exact point _
  · exact mix 30 61 (by decide) (by decide) (point _) (point _)

def select (t : thirtyOne.Pair) : Exact (selected t) :=
  fair ((order true t).bind (fun z => (level31.next (by decide)).vacant true z))
    ((level31.next (by decide)).vacant true (.d (.inl t.2) (.inl t.1)))

def fundamental : Exact law63 :=
  mix 4 315 (by decide) (by decide) ((left.cross right).bind select)
    ((rest.cross rest).bind (fun t => (level31.next (by decide)).vacant true (.d t.1 t.2)))

def optionalWin : ∀ z, Exact (onWinner z)
  | .inl (.d _ _) => point _
  | .inr (.u _ _) => fair (point _) (point _)
  | .inl (.e _ _ _) | .inr (.q _ _) => point none

def ordered (x y : fifteen.Next) : Exact (onOrdered x y) := by
  unfold onOrdered
  split
  · exact (optionalWin x).map _
  · exact point none

def drawn : ∀ z, Exact (firstDraw z)
  | .inr (.u x y) => fair (ordered x y) (ordered y x)
  | .inl _ | .inr (.q _ _) => point none

def eligible : Exact first5 := (fundamental.bind drawn).choose _

def initial (b : Bool) : Exact (thirtyOne.initial first5 b) :=
  (eligible.bind (order b)).map Sum.inl

def expose : ∀ z, Exact (thirtyOne.exposed z)
  | .inr (.u _ _) => fair (point _) (point _)
  | .inl t => point (some t)
  | .inr (.q _ _) => point none

def lowGroup : Exact classX := fundamental.restrict scoreX
def pool : Exact pool5 := fundamental.restrict scoreV
def exposedV : Exact orientedV := (pool.bind expose).choose _
def visitedV : Exact high5 :=
  (pool.bind (fun z => Costed.base5.toReady.high true z)).map (asKnown layer5 default63)

open TermCheck.PrefixData

def inputsAt : ∀ s, Exact (inputs s)
  | .oriented => ((lowGroup.bind expose).choose default63).map Sum.inl
  | .directed => ((fundamental.restrict highPrefix).map (asKnown layer5 default63)).map Sum.inl
  | .low => lowGroup
  | .nine => fundamental.restrict scoreZ
  | .safe => fundamental.restrict unreserved
  | .left0 => (exposedV.restrict (fun x => exposureClass x == 0)).map Sum.inl
  | .left1 => (exposedV.restrict (fun x => exposureClass x == 1)).map Sum.inl
  | .right0 => (visitedV.restrict (fun x => losingClass x == 0)).map Sum.inl
  | .right1 => (visitedV.restrict (fun x => losingClass x == 1)).map Sum.inl
  | .pool => pool

def entry (s : Source) (w : Guard.Word) : Value ((charges s).price w) :=
  Costed.price (inputsAt s) w

end Execute
end
end HeapBounds.Truncation.Concrete.Count

#print axioms HeapBounds.Truncation.Concrete.Count.Execute.fundamental

#print axioms HeapBounds.Truncation.Concrete.Count.Execute.entry
