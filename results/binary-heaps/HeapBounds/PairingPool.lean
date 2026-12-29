import HeapBounds.PairingTransition

/-! Two outcomes when the low letter is passed to a selected child.
The continuation event depends on the visited state only. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

namespace Transition
variable {n v c p : ℕ} (a : Level n v c p) (e : IsEmpty a.Pending)

open Guard.Letter
variable [Fintype a.S] (D : Concrete.Dist a.S) (q : a.S → Bool)

theorem picked (b : Bool) (f : a.S → a.S → ℝ) :
    law a e D (split a q b f) =
    loose (n:=n) * ((a.machine e).following D L).eval
      (fun x => if q x = b then D.eval (f x) else 0) := by
  simp only [law,two,split,Level.dir,Level.unknown,Dist.const,mul_zero,zero_add,Dist.mul]
  congr 1
  apply congrArg D.eval
  funext x
  rw [reverse D ((a.machine e).run false x).out (fun y u => if q u = b then f u y else 0)]
  change ((a.machine e).run false x).out.eval _ =
    ((a.machine e).run false x).out.eval _
  apply congrArg ((a.machine e).run false x).out.eval
  funext u
  by_cases h : q u = b <;> simp [h,Dist.const]

theorem reserve (h : (a.machine e).Highest D n q) (f : a.S → a.S → ℝ) :
    law a e D (split a q false f) =
    loose (n:=n) * (((a.machine e).following D H).eval (fun x => D.eval (f x)) / n) := by
  rw [picked,← h]
  congr 2
  funext u
  cases q u <;> simp

theorem continue_eq (hn : 1 < n) (h : (a.machine e).Highest D n q) (f : a.Next → ℝ) :
    law a e D (split a q true (fun x y => f (a.unknown x y))) =
    loose (n:=n) * (1-1/(n:ℝ)) * (a.continuing e D q).eval f := by
  let M := a.machine e
  let g (x : a.S) := D.eval (fun y => f (a.unknown x y))
  have z : (M.following D L).eval (fun x => if q x then g x else 0) =
      (M.following D L).eval g - (M.following D H).eval g / n := by
    rw [← h g,← Dist.sub]
    apply congrArg (M.following D L).eval
    funext x
    cases q x <;> simp
  rw [picked]
  change loose (n:=n) * (M.following D L).eval (fun x => if q x then g x else 0) =
    _ * ((M.following D L).given q).eval g
  rw [z,M.selected_low hn h]
  have : 1 < (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) - 1 := by linarith
  field_simp

end Transition
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Transition.continue_eq
#print axioms HeapBounds.Inventory.Pairing.Transition.reserve
