import HeapBounds.SerialMoments
import HeapBounds.RollGuard

/-! A finite sum of products for each starting observation. The two inputs
have size fifteen, so each scalar factor can be transported independently. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


abbrev X := fifteen.S
abbrev G := fifteen.Pending

def d (x y : X) : S31 := fifteen.dir x y
def u (x y : X) : S31 := fifteen.unknown x y
def q (x : G) (y : X) : S31 := .inr (.q x y)

structure Split (f : S31 → ℝ) where
  dir : Separate (fun x y => f (d x y))
  openPair : Separate (fun x y => f (u x y))
  debt : Separate (fun x y => f (q x y))

namespace Split
open Separate
variable {f g : S31 → ℝ}

def small : Costed fifteen := (Costed.tripleCost.next (by decide)).next (by decide)
def anchor : X := code 12

def constant {w : ℝ} (a : Value w) : Split (fun _ => w) where
  dir := Separate.const a
  openPair := Separate.const a
  debt := Separate.const a

def plus (s : Split f) (t : Split g) : Split (fun x => f x + g x) where
  dir := s.dir.add t.dir
  openPair := s.openPair.add t.openPair
  debt := s.debt.add t.debt

def halfSum (s : Split f) (t : Split g) : Split (fun x => (f x + g x)/2) := by
  have key (a b : ℝ) : Prob.half.combine a b = (a+b)/2 := by
    norm_num [Prob.half,Prob.reciprocal,Prob.combine]
    ring
  exact ⟨(fair s.dir t.dir).change (fun _ _ => key _ _),
    (fair s.openPair t.openPair).change (fun _ _ => key _ _),
    (fair s.debt t.debt).change (fun _ _ => key _ _)⟩

def last : Split (Serial.read 0) where
  dir := (left small.endFee).add (left small.endFee).flip
  openPair := (left small.endFee).add (left small.endFee).flip
  debt := (left (fun x => (small.clearFee true x).plus
    (Value.mean (level15.clear true x) small.endFee))).add (left small.endFee).flip

def high (s : Split f) : Split (fun t => (thirtyOne.high true t).price f) where
  dir := (left (fun x => Closing.bottom.highFee true (d x anchor))).add
    (s.dir.draw (level15.high true))
  openPair :=
    let a := left (B := X) (fun x => (small.highFee true x).plus (Value.ofNat 2))
    let b := s.dir.draw (level15.high true)
    (fair a a.flip).add (fair b b.flip)
  debt := (left (fun x => Closing.bottom.highFee true (q x anchor))).add
    (s.debt.draw (level15.pending true))

def highWord : ∀ k, Split (Serial.read k)
  | 0 => last
  | k+1 => (highWord k).high

def back (s : Split f) : Separate (fun z y => f (fifteen.returned y z)) :=
  (s.openPair.either s.debt).change (by intro z y; cases z <;> rfl)

def seed (s : Split f) : Separate (fun x y => (fill31 (.d x y)).eval f) :=
  mix 31 (by decide) (s.dir.draw (level15.high true)) (s.back.draw (level15.low true))

def charges : Split (fun x => (thirtyOne.low true x).fee) where
  dir := left (fun x => Closing.bottom.lowFee true (d x anchor))
  openPair :=
    let a := left (B := X) (fun x => small.orderedFee true x anchor)
    (fair a a.flip).add (Separate.const (Value.ofNat 1))
  debt := left (fun x => Closing.bottom.lowFee true (q x anchor))

def post {r : S31 ⊕ P31 → ℝ} (s : Split (fun x => r (.inl x)))
    (t : Separate (fun x y : X => r (.inr (x,y)))) :
    Split (fun x => (thirtyOne.low true x).out.eval r) where
  dir := s.seed
  openPair := fair s.seed s.seed.flip
  debt := fair (t.draw (level15.clear true)) (t.flip.draw (level15.clear true))

def regular : Split Serial.regular :=
  post (r := High.normal) (constant Value.one) (Separate.const Value.zero)

def fee : Split Serial.fee :=
  charges.plus (post (r := fun z => (thirtyOne.resolve z).fee)
    (constant Value.zero) (left (fun x => Closing.bottom.clearFee true (x,anchor))))

def wait : ∀ k, Separate (fun x y : X => Serial.wait k (x,y))
  | 0 => (left (fun x => Closing.bottom.clearFee true (x,anchor))).add last.seed
  | k+1 => (left (fun x => Closing.bottom.pendingFee true (x,anchor))).add
      ((wait k).draw (level15.high true))

def gap : ∀ k, Value (Serial.gap k)
  | 0 => Value.zero
  | k+1 => (Value.ofNat (k+1)).plus Value.one

def terminal (k : ℕ) : Split (Serial.terminal k) :=
  charges.plus (post (r := Serial.endPay k)
    ((constant (gap k)).plus ((highWord 0).halfSum (highWord k)))
    ((Separate.const (Value.ofNat k)).add (wait k)))

def observe : ∀ z, Split (Serial.value z)
  | .unit => constant Value.one
  | .fee => fee
  | .reg => regular
  | .h0 => highWord 0
  | .h1 => highWord 1
  | .h2 => highWord 2
  | .t0 => terminal 0
  | .t1 => terminal 1
  | .t2 => terminal 2

end Split

end
end HeapBounds.Truncation.Concrete.Count.Roll

