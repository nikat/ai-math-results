import MSSC.ShapeLogic

/-! The mask values for both quota descriptions are determined by
the shift mask, the key, and their one common intersection. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n : Nat} (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

theorem leftA_eq : (leftA m a g).val = (mask (m.D a)).val &&& g.val :=
  Tier.leftA_val m a g

theorem leftA_le_mask : (leftA m a g).val ≤ (mask (m.D a)).val := by
  rw [leftA_eq]
  exact Nat.and_le_left

theorem leftA_le_key : (leftA m a g).val ≤ g.val := by
  rw [leftA_eq]
  exact Nat.and_le_right

theorem leftB_eq :
    (leftB m a g).val = (mask (m.D a)).val + g.val - 2*(leftA m a g).val := by
  rw [leftA_eq,Tier.leftB_val]

theorem rightA_eq : (rightA m a g).val = g.val - (leftA m a g).val :=
  Nat.eq_sub_of_add_eq' (Tier.joint_add_outside m a g)

theorem rightB_eq : (rightB m a g).val = (leftA m a g).val := rfl

theorem rightTop_eq :
    (rightTop m a g).val = (mask (m.D a)).val + g.val - (leftA m a g).val := by
  have outside : (mask (m.D a)).val + (rightA m a g).val = (rightTop m a g).val := by
    unfold rightA Join.outside rightTop
    rw [mask_add _ _ (by intro i hi; simp [hi])]
    have bits : (fun i => m.D a i || (!m.D a i && bitsOf g i)) =
        (fun i => m.D a i || bitsOf g i) := by
      funext i
      cases m.D a i <;> simp
    rw [bits]
  have := Tier.joint_add_outside m a g
  omega

theorem mask_full (n : Nat) : (mask (fun _ : Fin n => true)).val = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (mask (fun _ : Fin n => true)).val * 2 + 1 = 2^(n+1)-1
    rw [ih,Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

theorem leftFree_eq :
    (mask (leftFree m a g)).val = 2^n-1-(rightTop m a g).val := by
  apply Nat.eq_sub_of_add_eq'
  unfold rightTop leftFree
  rw [mask_add _ _ (by intro i hi; simp at hi; rcases hi with h | h <;> simp [h])]
  have bits : (fun i => (m.D a i || bitsOf g i) || (!m.D a i && !bitsOf g i)) =
      (fun _ => true) := by
    funext i
    cases m.D a i <;> cases bitsOf g i <;> rfl
  rw [bits,mask_full]

theorem rightFree_eq :
    (mask (rightFree m a g)).val = (mask (m.D a)).val - (leftA m a g).val := by
  apply Nat.eq_sub_of_add_eq'
  unfold leftA Join.common rightFree
  rw [mask_add _ _ (by intro i hi; simp at hi; simp [hi.2])]
  have bits : (fun i => (m.D a i && bitsOf g i) || (m.D a i && !bitsOf g i)) =
      m.D a := by
    funext i
    cases bitsOf g i <;> simp
  rw [bits]

end MSSC.RAM.Flow.ShapeK
