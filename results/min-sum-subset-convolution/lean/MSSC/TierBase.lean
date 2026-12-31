import MSSC.ChooseDescriptions
import MSSC.TierValid

/-! Numeric forms of the two pairs of base masks for one key.
A single intersection suffices for all four bases. -/
namespace MSSC.Covering.Tier
open Quota

variable {n : Nat} (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

theorem leftA_val : (leftA m a g).val = (mask (m.D a)).val &&& g.val := by
  let k : Index n := ⟨(mask (m.D a)).val &&& g.val,Nat.and_lt_two_pow _ g.isLt⟩
  suffices leftA m a g = k from congrArg Fin.val this
  apply index_ext
  intro i
  simp only [leftA,Join.common,k,Nat.testBit_and,mask_bit,bitsOf]

theorem rightB_val : (rightB m a g).val = (mask (m.D a)).val &&& g.val :=
  leftA_val m a g

theorem joint_add_outside : (leftA m a g).val + (rightA m a g).val = g.val := by
  unfold leftA rightA Join.common Join.outside
  rw [mask_add _ _ (by intro i hi; simp at hi; simp [hi.1])]
  have bits : (fun i => (m.D a i && bitsOf g i) || (!m.D a i && bitsOf g i)) =
      bitsOf g := by
    funext i
    cases m.D a i <;> simp
  rw [bits,mask_bitsOf]

theorem rightA_val : (rightA m a g).val = g.val - ((mask (m.D a)).val &&& g.val) := by
  rw [← leftA_val]
  exact Nat.eq_sub_of_add_eq' (joint_add_outside m a g)

theorem leftB_val : (leftB m a g).val =
    (mask (m.D a)).val + g.val - 2 * ((mask (m.D a)).val &&& g.val) := by
  let h := fun i => m.D a i && !bitsOf g i
  have split : (leftA m a g).val + (mask h).val = (mask (m.D a)).val := by
    unfold leftA Join.common
    rw [mask_add _ _ (by intro i hi; simp at hi; simp [h,hi.2])]
    have bits : (fun i => (m.D a i && bitsOf g i) || h i) = m.D a := by
      funext i
      unfold h
      cases bitsOf g i <;> simp
    rw [bits]
  have join : (mask h).val + (rightA m a g).val = (leftB m a g).val := by
    unfold rightA Join.outside leftB
    rw [mask_add _ _ (by intro i hi; simp [h] at hi; simp [hi.1])]
    have bits : (fun i => h i || (!m.D a i && bitsOf g i)) =
        (fun i => if m.D a i then !bitsOf g i else bitsOf g i) := by
      funext i
      unfold h
      cases m.D a i <;> simp
    rw [bits]
  rw [← leftA_val]
  have := joint_add_outside m a g
  omega

theorem disjoint_iff :
    (∀ i, m.D a i = true → bitsOf g i = false) ↔ (mask (m.D a)).val &&& g.val = 0 := by
  rw [← leftA_val]
  constructor
  · intro off
    let z : Index n := ⟨0,Nat.two_pow_pos n⟩
    suffices leftA m a g = z from congrArg Fin.val this
    apply index_ext
    intro i
    rw [leftA,Join.common,mask_bit]
    cases e : m.D a i with
    | true => simp [z,off i e]
    | false => simp [z]
  · intro eq i hi
    have h := congrArg (fun v : Nat => v.testBit i.val) eq
    simpa [leftA,Join.common,mask_bit,hi] using h

theorem rightEnabled_false_iff (ps : List (Part n)) :
    rightEnabled m a g ps = false ↔ (mask (m.D a)).val &&& g.val = 0 ∧
      ∀ p ∈ ps, p.positions.countP (fun i => m.D a i || bitsOf g i) = p.quota := by
  have bits : bitsOf (rightTop m a g) = (fun i => m.D a i || bitsOf g i) :=
    funext fun i => mask_bit _ i
  rw [rightDisabled_iff,disjoint_iff,Layer,bits]

end MSSC.Covering.Tier
