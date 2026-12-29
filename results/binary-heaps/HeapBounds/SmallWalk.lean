import HeapBounds.SmallIndex
import HeapBounds.RollField
import HeapBounds.StakeLayer

/-! The low transition at fifteen keys settles a returned child
immediately. Each row is a list of destinations and integer weights. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Stake
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

def settleGame : ∀ z, Game (settle fifteen true z)
  | .inl x => Game.point x
  | .inr p => Stake.level15.clear true p

def lottery (x : X) : Game (low fifteen x) :=
  (Stake.level15.low true x).bind settleGame

abbrev Row := List (ℕ × ℕ)

def leaf (x : X) (n : ℕ) : Option Row :=
  if index x < 240 then some [(index x,n)] else none

def generate (n i : ℕ) :=
  (lottery (unrank i)).run List.append leaf n

def total (p : X → ℝ) : Row → ℝ
  | [] => 0
  | (j,w)::t => w*p (unrank j) + total p t

theorem total_add (p : X → ℝ) (r s : Row) :
    total p (r++s) = total p r + total p s := by
  induction r with
  | nil => simp [total]
  | cons a r h => simp only [List.cons_append,total,h,add_assoc]

theorem generated {n i : ℕ} {r : Row} (h : generate n i = some r) (p : X → ℝ) :
    total p r = n*(low fifteen (unrank i)).eval p := by
  apply (lottery (unrank i)).ok (total p) p (total_add p) _ h
  intro x k u e
  unfold leaf at e
  split at e
  · rename_i h
    obtain rfl := Option.some.inj e
    rw [total,total,inverse x h,add_zero]
  · contradiction

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
