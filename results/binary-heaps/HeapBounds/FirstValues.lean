import HeapBounds.FirstRecord
import HeapBounds.SmallValues

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Exact witnesses for all nine original observations. -/
open Serial.Hist (Group rows eval Rows)

def regV (x : S31) : Value (Serial.regular x) :=
  Value.mean (level31.low true x) (f:=High.normal) fun z =>
    match z with
    | .inl _ => Value.one
    | .inr _ => Value.zero

def endV (k : ℕ) (z : S31 ⊕ P31) : Value (Serial.endPay k z) :=
  match z with
  | .inl x =>
    let gap : Value (Serial.gap k) :=
      if e : k = 0 then Value.zero.adjust (by simp [Serial.gap,e]) else
        ((Value.ofNat k).plus Value.one).adjust (by simp [Serial.gap,e])
    gap.plus ((Value.fair (High.upValue 0 x) (High.upValue k x)).adjust (by
      simp only [Serial.read,Prob.half,Prob.reciprocal,Prob.combine]
      push_cast
      ring))
  | .inr p => (Value.ofNat k).plus (Small.wv k p)

def terminalV (k : ℕ) (x : S31) : Value (Serial.terminal k x) :=
  (Closing.bottom.lowFee true x).plus (Value.mean (level31.low true x) (endV k))

def amountV : ∀ z x, Value (Serial.value z x)
  | .unit,_ => Value.one
  | .fee,x => Small.fv x
  | .reg,x => regV x
  | .h0,x => High.upValue 0 x
  | .h1,x => High.upValue 1 x
  | .h2,x => High.upValue 2 x
  | .t0,x => terminalV 0 x
  | .t1,x => terminalV 1 x
  | .t2,x => terminalV 2 x

theorem tagged_zero (k : ℕ) (x : K31) : correction k (.inl x) = 0 := by
  rw [correction,ordinary_zero]
  exact (fill31 x).const 0

theorem release_zero (k : ℕ) (x : fifteen.Known) (y : X) (b : Bool) :
    gate31 (correction k) 0 b x y = 0 := by
  erw [gate31,base_gate]
  have e : (fifteen.J true x).out.eval (fun z => correction k (.inl (.e b z y))) = 0 := by
    exact (congrArg (fifteen.J true x).out.eval (funext fun z => tagged_zero k (.e b z y))).trans
      (Dist.const _ _)
  have a : (release fifteen b x).eval (fun z => orient b
      (fun s t => correction k (fifteen.dir s t)) z y) = 0 := by
    refine (congrArg (release fifteen b x).eval ?_).trans (Dist.const _ _)
    funext z
    cases b
    · exact tagged_zero k (.d z y)
    · exact tagged_zero k (.d y z)
  erw [e,a]
  unfold stay Prob.combine
  ring

def gateV : ∀ z x, Value (guardOnly (observe z) 0 x)
  | _,.inl (.d _ _) | _,.inr (.u _ _) | _,.inr (.q _ _) => Value.zero
  | .fee,.inl (.e b x y) => Value.mean (level31.vacant true (.e b x y)) Small.fv
  | .reg,.inl (.e b x y) => Value.mean (level31.vacant true (.e b x y)) regV
  | .h0,.inl (.e b x y) => Value.mean (level31.vacant true (.e b x y)) (High.upValue 0)
  | .h1,.inl (.e b x y) => Value.mean (level31.vacant true (.e b x y)) (High.upValue 1)
  | .h2,.inl (.e b x y) => Value.mean (level31.vacant true (.e b x y)) (High.upValue 2)
  | .a1,.inl (.e b x y) => Value.zero.adjust (release_zero 1 x y b).symm
  | .a2,.inl (.e b x y) => Value.zero.adjust (release_zero 2 x y b).symm

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
