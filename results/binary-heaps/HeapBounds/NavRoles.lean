import HeapBounds.NavTariff
import HeapBounds.SortingDemand

/-! Classify a raw output before normalizing its mark. The role
and normalization are distinct, since normalization may permute
the touched child with the other child. -/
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


open Inventory Inventory.Pairing

def role (a : Level n v h p) (q : a.S → Bool) : Kind → a.Next → Role
  | .left,.inr (.u _ _) => .left
  | .keep,.inl (.d _ _) => .right
  | .keep,.inr (.u x _) => if q x then .keep else .retired
  | _,_ => .retired

variable (a : Level n v h p) (q : a.S → Bool) (f : a.Next → ℝ)

def observe (j : Role) (u : Kind) (t : a.Next) :=
  if role a q u t = j then f t else 0

theorem left_obs (t : a.Next) :
    observe a q f .left .left t = Transition.left a f t := by
  rcases t with z | (⟨x,y⟩|⟨x,y⟩) <;> rfl

theorem right_obs (t : a.Next) :
    observe a q f .right .keep t = Transition.right a f t := by
  rcases t with (⟨x,y⟩ | ⟨b,x,y⟩) | (⟨x,y⟩|⟨x,y⟩)
  · rfl
  · rfl
  · cases hq : q x <;> simp [observe,role,hq,Transition.right]
  · rfl

theorem keep_obs (t : a.Next) :
    observe a q f .keep .keep t =
      Transition.split a q true (fun x y => f (a.unknown x y)) t := by
  rcases t with (⟨x,y⟩ | ⟨b,x,y⟩) | (⟨x,y⟩|⟨x,y⟩)
  · rfl
  · rfl
  · cases hq : q x <;> simp [observe,role,hq,Transition.split,Level.unknown]
  · rfl

theorem unneeded (t : a.Next) :
    observe a q f .right .left t = 0 ∧ observe a q f .keep .left t = 0 ∧
      observe a q f .left .keep t = 0 := by
  rcases t with (⟨x,y⟩ | ⟨b,x,y⟩) | (⟨x,y⟩|⟨x,y⟩)
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨rfl,rfl,?_⟩
    cases hq : q x <;> simp [observe,role,hq]
  · exact ⟨rfl,rfl,rfl⟩

theorem need_book (s : Shelf) (q : s.live.a.S → Bool) (t : s.live.a.Next)
    (h : role s.live.a q .keep t ≠ .retired) : reserved s q t = false := by
  rcases t with z | (⟨x,y⟩|⟨x,y⟩)
  · rfl
  · cases hq : q x <;> simp [role,reserved,hq] at h ⊢
  · rfl

#print axioms keep_obs
end Wake
end
end HeapBounds.Upper
