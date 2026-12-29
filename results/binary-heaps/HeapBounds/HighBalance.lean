import HeapBounds.HighGuard
import HeapBounds.HighAnchor

/-!
# One marginal for all nonempty high words

Only one unconditioned lottery on 31-key outputs remains. The correction
includes the change in the matched classes and removal of the known
high anchor. All terms inside the remaining mean are nonnegative.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary Inventory.Lower.ThirtyOne
open Closing (F knownF)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 350000
set_option Elab.async false

def projection (k : ℕ) (x : thirtyOne.S) :=
  D k x Closing.fixed + (32/63)*F x + (31/63)*up k x

theorem left_change (n : ℕ) : leftSide.eval (adjustL (n+1)) = leftChange (n+1) := by
  apply Marginal.left_const
  exact left_adjust n

theorem right_change (k : ℕ) :
    rightSide.eval (adjustR k) = rightChange k (4586/899) := by
  have h : rightSide.eval (adjustR k) =
      rightSide.eval (fun x => rightChange k (Join.hi (.inl x))) := by
    rw [← sub_eq_zero,← Dist.sub]
    have p : 0 < law31.probability right31 := by rw [right_probability]; norm_num
    let g := asKnown thirtyOne default31
    apply Dist.constant_given law31 right31 p
      (fun x => adjustR k (g x) - rightChange k (Join.hi (.inl (g x)))) 0
    intro x hx
    exact sub_eq_zero.mpr (right_adjust _ _ (by unfold g; erw [known_right x hx]; exact hx))
  have e : rightSide.eval (fun x => Join.hi (.inl x)) = 4586/899 := by
    have m := Join.right_high
    rw [rightHigh,right_exact,right_pieces.2.1] at m
    linarith
  rw [h]
  simp only [rightChange,div_eq_inv_mul,Dist.add,Dist.const,Dist.mul,Dist.sub,e]

theorem reduce (n : ℕ) :
    let k := n+1
    plainCost law63 (word k) =
      law31.eval (projection k) - (31/63)*anchor k +
        (2/315)*(leftSide.eval (adjustL k) + rightSide.eval (adjustR k)) := by
  dsimp only
  rw [ordinary,conserve]
  have pl : projection (n+1) = fun x =>
      D (n+1) x Closing.fixed + (32/63)*F x + (31/63)*up (n+1) x := rfl
  have l : adjustL (n+1) = fun x =>
      (30/61)*E (n+1) false x Closing.fixed - D (n+1) (.inl x) Closing.fixed +
        (31/61)*knownF x - (31/63)*extra (n+1) (.inl x) := rfl
  have r : adjustR (n+1) = fun x =>
      (31/61)*(E (n+1) true x Closing.fixed-knownF x) - (31/63)*extra (n+1) (.inl x) := rfl
  simp only [selectedMean,restMean,pl,l,r,f_apply,extra,anchor,regular_mean,Dist.add,
    Dist.sub,Dist.const,Dist.mul]
  ring

theorem balance (n : ℕ) :
    let k := n+1
    plainCost law63 (word k) =
      law31.eval (projection k) - (31/63)*anchor k +
        (2/315)*(leftChange k + rightChange k (4586/899)) := by
  dsimp only
  rw [reduce,left_change,right_change]

theorem anchor_three : up 3 Closing.fixed = 17 := by
  have e := value_check (upValue 3 Closing.fixed) (i := 17) (j := 1) (by decide) (by decide +kernel)
  norm_num at e
  exact e

theorem one :
    plainCost law63 [.H] = 2045000092531/181379992500 ↔
    law31.eval (projection 1) = 131322738313/8920327500 := by
  change plainCost law63 (word (0+1)) = _ ↔ _
  rw [balance]
  norm_num [leftChange,rightChange,anchor,anchor_one,anchor_two]
  constructor <;> intro h <;> linarith

theorem two :
    plainCost law63 [.H,.H] = 9399978321593/544139977500 ↔
    law31.eval (projection 2) = 206795620813/8920327500 := by
  change plainCost law63 (word (1+1)) = _ ↔ _
  rw [balance]
  norm_num [leftChange,rightChange,anchor,anchor_two,anchor_three]
  constructor <;> intro h <;> linarith

end
end HeapBounds.Truncation.Concrete.Count.High

#print axioms HeapBounds.Truncation.Concrete.Count.High.balance
#print axioms HeapBounds.Truncation.Concrete.Count.High.two
