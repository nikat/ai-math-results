import HeapBounds.CloseSide

/-!
# High-only continuations at the 63-key boundary

The projected input has one varying child. A high input returns
without a pending vacancy. The local subroutine can therefore be
iterated on the unsealed child without running a low call.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary Execute
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

def word (n : ℕ) : Guard.Word := List.replicate n .H

def up : ℕ → thirtyOne.S → ℝ
  | 0, x => Closing.F x
  | n+1, x => (thirtyOne.high true x).price (up n)

def upValue : ∀ n x, Value (up n x)
  | 0,x => Closing.bottom.endFee x
  | n+1,x => (Closing.bottom.highFee true x).plus
    (Value.mean (Closing.bottom.toReady.high true x) (upValue n))

def price (n : ℕ) (x : layer5.S) := run5.quote x (word n)
def bill (n : ℕ) (t : thirtyOne.Directed) := (unsealed.vacant true t).out.eval (price n)
def D (n : ℕ) (x y : thirtyOne.S) := bill n (.d x y)
def E (n : ℕ) (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) := bill n (.e b x y)

def amount (n : ℕ) (t : thirtyOne.Directed) : Value (bill n t) :=
  Value.mean (Closing.top.toReady.vacant true t) (Costed.base5.word sealed5 (word n))

def before (n : ℕ) : Value (residual.eval (up n)) := Value.mean rest (upValue n)
def after (n : ℕ) : Value (residual.eval (fun x => D n x Closing.fixed)) :=
  Value.mean rest (fun x => amount n (.d x Closing.fixed))
def leftG (n : ℕ) : Value (leftSide.eval (fun x => E n false x Closing.fixed)) :=
  Value.mean left (fun x => amount n (.e false x Closing.fixed))
def rightG (n : ℕ) : Value (rightSide.eval (fun x => E n true x Closing.fixed)) :=
  Value.mean right (fun x => amount n (.e true x Closing.fixed))
def rightD (n : ℕ) : Value (rightSide.eval (fun x => D n (.inl x) Closing.fixed)) :=
  Value.mean right (fun x => amount n (.d (.inl x) Closing.fixed))

theorem value_check {x : ℝ} (v : Value x) {i j : ℕ} (hp : 0 < j)
    (h : check v.part i j = true) : x = (i:ℝ) / j :=
  v.valid.symm.trans (checked h hp)


end
end HeapBounds.Truncation.Concrete.Count.High

