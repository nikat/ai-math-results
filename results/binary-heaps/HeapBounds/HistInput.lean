import HeapBounds.HistList

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Four selected and three ordinary measures on ordered states. -/

inductive Group
  | left | right | rest | picked | opened | winner | loser

def lift (f : S31 → ℝ) : Adaptive.Pay := fun x => f (.inl x)

def value (g : Group) (f : S31 → ℝ) : ℝ :=
  match g with
  | .left => leftSide.eval (lift f)
  | .right => rightSide.eval (lift f)
  | .rest => residual.eval f
  | .picked => Adaptive.L (lift f)
  | .opened => Adaptive.R (lift f)
  | .winner => Adaptive.X (lift f)
  | .loser => Adaptive.Y (lift f)

def family : Group → Adaptive.Family
  | .left | .picked => .picked
  | .right | .opened => .opened
  | .rest | .winner => .winner
  | .loser => .loser

def size (g : Group) := Adaptive.scale (family g)

inductive Mode | plain | draw | pay
def mode : Group → Mode
  | .left | .right | .rest => .plain
  | .picked | .winner => .draw
  | .opened | .loser => .pay

def sell (m : Mode) (x : S31) (n : ℕ) : Option Rows :=
  match m with
  | .plain => some [(x,n)]
  | .draw => (Adaptive.select x).run add (fun z k => match z with
    | some y => some [(.inl y,k)]
    | none => some []) n
  | .pay => (Stake.level31.low true x).run add (fun z k => match z with
    | .inl y => if right31 y then some [(.inl (asKnown thirtyOne default31 y),k)] else some []
    | .inr _ => some []) n

def price : Mode → (S31 → ℝ) → S31 → ℝ
  | .plain => id
  | .draw => fun f => Adaptive.winner (lift f)
  | .pay => fun f => Adaptive.loser (lift f)

theorem sell_ok (f : S31 → ℝ) {m : Mode} {x : S31} {n : ℕ} {s : Rows}
    (h : sell m x n = some s) : eval f s = n * price m f x := by
  cases m with
  | plain =>
    cases h
    simp [eval,price]
  | draw =>
    refine (Adaptive.select x).ok _ _ (add_ok f) ?_ h
    intro z k t e
    cases z <;> cases e <;> simp [eval,Adaptive.receive,lift]
  | pay =>
    refine (Stake.level31.low true x).ok _ _ (add_ok f) ?_ h
    intro z k t e
    cases z with
    | inr p =>
      cases e
      simp [eval,Adaptive.taken]
    | inl y =>
      cases hy : right31 y <;> simp [hy] at e <;> subst t <;>
        simp [eval,Adaptive.taken,Adaptive.gated,lift,hy]

def play (g : Group) (x : S31) (n : ℕ) : Option Rows :=
  if Adaptive.funds (family g) x = 0 then some [] else
    sell (mode g) x (n*Adaptive.funds (family g) x)

def build (g : Group) := Stake.all31.run add (play g) Stake.seed

theorem play_ok (g : Group) (f : S31 → ℝ) (x : S31) (n : ℕ) (s : Rows)
    (h : play g x n = some s) :
    eval f s = n * (Adaptive.funds (family g) x * price (mode g) f x) := by
  unfold play at h
  split at h
  · rename_i hz
    cases h
    simp [hz,eval]
  rw [← mul_assoc,← Nat.cast_mul]
  exact sell_ok f h

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
