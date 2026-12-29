import HeapBounds.CloseBalance
import HeapBounds.FiniteLaw

/-! The unselected two-child completion, projected onto one output.
The same child can be used twice because the price is additive. -/
namespace HeapBounds.Truncation.Concrete.Count.Closing
open Boundary
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option Elab.async false

def twinPart (x : thirtyOne.S) : Part :=
  (top.toReady.vacant true (.d x x)).run fun t => (top.endFee t).part

def row (c : Token) := (Finite.outputLaw c).run twinPart

theorem row_ok (c : Token) : (row c).val = (output c).eval twin := by
  rw [row,Exact.ok]
  apply congrArg (output c).eval
  funext x
  rw [twinPart,Exact.ok]
  exact congrArg _ (funext fun t => (top.endFee t).valid)

theorem row_eq (c : Token) (i j : ℕ) (hp : 0 < j)
    (h : check (row c) i j = true) : (output c).eval twin = (i:ℝ)/j :=
  (row_ok c).symm.trans (checked h hp)

theorem twin_0 : (output (.held 0)).eval twin = 18544/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 0) 18544 9765 (by decide) (by decide +kernel)

theorem twin_1 : (output (.held 1)).eval twin = 18364/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 1) 18364 9765 (by decide) (by decide +kernel)

theorem twin_2 : (output (.held 2)).eval twin = 4838/1953 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 2) 4838 1953 (by decide) (by decide +kernel)

theorem twin_3 : (output (.held 3)).eval twin = 21262/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 3) 21262 9765 (by decide) (by decide +kernel)

theorem twin_4 : (output (.held 4)).eval twin = 18364/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 4) 18364 9765 (by decide) (by decide +kernel)

theorem twin_6 : (output (.held 6)).eval twin = 18184/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 6) 18184 9765 (by decide) (by decide +kernel)

theorem twin_8 : (output (.held 8)).eval twin = 21082/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 8) 21082 9765 (by decide) (by decide +kernel)

theorem twin_9 : (output (.held 9)).eval twin = 18184/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 9) 18184 9765 (by decide) (by decide +kernel)

theorem twin_18 : (output (.held 18)).eval twin = 24116/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 18) 24116 9765 (by decide) (by decide +kernel)

theorem twin_19 : (output (.held 19)).eval twin = 21082/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 19) 21082 9765 (by decide) (by decide +kernel)

theorem twin_24 : (output (.held 24)).eval twin = 18184/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 24) 18184 9765 (by decide) (by decide +kernel)

theorem twin_25 : (output (.held 25)).eval twin = 18544/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 25) 18544 9765 (by decide) (by decide +kernel)

theorem twin_28 : (output (.held 28)).eval twin = 18964/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 28) 18964 9765 (by decide) (by decide +kernel)

theorem twin_30 : (output (.held 30)).eval twin = 18184/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 30) 18184 9765 (by decide) (by decide +kernel)

theorem twin_31 : (output (.held 31)).eval twin = 18184/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 31) 18184 9765 (by decide) (by decide +kernel)

theorem twin_33 : (output (.held 33)).eval twin = 18604/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 33) 18604 9765 (by decide) (by decide +kernel)

theorem twin_34 : (output (.held 34)).eval twin = 18184/9765 := by
  simpa only [Nat.cast_ofNat] using row_eq (.held 34) 18184 9765 (by decide) (by decide +kernel)

theorem twin_mixed : (output .mixed).eval twin = 2932/1953 := by
  simpa only [Nat.cast_ofNat] using row_eq .mixed 2932 1953 (by decide) (by decide +kernel)

theorem twin_same : (output .same).eval twin = 1168/651 := by
  simpa only [Nat.cast_ofNat] using row_eq .same 1168 651 (by decide) (by decide +kernel)

theorem twin_mean : law31.eval twin = 34792/48825 + 25048/19845 := by
  change token.eval (fun t => (output t).eval twin) = _
  rw [token_eval]
  norm_num [Inventory.Lower.ThirtyOne.combine,Inventory.Lower.Fifteen.Allocation.ready_law,
    twin_0,twin_1,twin_2,twin_3,twin_4,twin_6,twin_8,
    twin_9,twin_18,twin_19,twin_24,twin_25,
    twin_28,twin_30,twin_31,twin_33,twin_34,twin_mixed,twin_same]
  ring

theorem ordinary_empty : plainCost law63 [] = 6066896/3075975 := by
  rw [balance,twin_mean]
  norm_num

end
end HeapBounds.Truncation.Concrete.Count.Closing

#print axioms HeapBounds.Truncation.Concrete.Count.Closing.ordinary_empty
