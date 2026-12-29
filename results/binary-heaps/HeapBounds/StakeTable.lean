import HeapBounds.StakeRows

/-! Score tail tables and accumulation of the untouched law. -/
namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

inductive Table where
  | last (v : V)
  | cons (v : V) (tail : Table)

namespace Table
def get : Table → ℕ → V
  | .last x,_ => x
  | .cons x _,0 => x
  | .cons _ xs,n+1 => get xs n


def shift (x : V) : Table → Table
  | last y => last (x.add y)
  | cons y ys => cons (x.add y) (shift x ys)

theorem shift_get (x : V) (y : Table) (n : ℕ) :
    (shift x y).get n = x.add (y.get n) := by
  induction n generalizing y with
  | zero => cases y <;> rfl
  | succ n ih => cases y <;> first | rfl | exact ih _

def add : Table → Table → Table
  | last x,y => shift x y
  | cons x xs,last y => cons (x.add y) (add xs (last y))
  | cons x xs,cons y ys => cons (x.add y) (add xs ys)

theorem get_add (n : ℕ) (x y : Table) : (add x y).get n = (x.get n).add (y.get n) := by
  induction n generalizing x y with
  | zero => cases x <;> cases y <;> rfl
  | succ n ih =>
    cases x with
    | last x => exact shift_get _ _ _
    | cons x xs => cases y <;> exact ih _ _

def fromAt (v : V) : ℕ → Table
  | 0 => last v
  | k+1 => cons V.zero (fromAt v k)

theorem fromAt_get (v : V) (n k : ℕ) :
    (fromAt v n).get k = if n ≤ k then v else V.zero := by
  induction n generalizing k with
  | zero => simp [fromAt,get]
  | succ n ih =>
    cases k <;> simp [fromAt,get,ih]

def val (q : Slot) (k : ℕ) (t : Table) := V.val q (t.get k)
theorem val_add (q : Slot) (k : ℕ) (x y : Table) :
    val q k (add x y) = val q k x + val q k y := by rw [val,get_add,V.read_add]; rfl
end Table

def units (x : thirtyOne.S) : ℕ := if right31 x then 0 else if left31 x then 1 else 32

def deposit (x : thirtyOne.S) (n : ℕ) :=
  if right31 x then some (Table.last V.zero) else
  (batch x (n*units x)).map fun y => Table.fromAt y (10-score31 x)

def seed : ℕ := (315000*29*31*30*15*14*7*6*3*2)^4

def build := all31.run Table.add deposit seed

end
end HeapBounds.Truncation.Concrete.Stake
