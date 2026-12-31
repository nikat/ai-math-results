import MSSC.RoleOrder

/-!
The three signed prefix values and the three labels are functions of
their own classes. A permutation of the classes leaves both sums unchanged.
The third tensor argument is the complement of the third reordered class,
even when the original output is assigned to one of the two input axes.
-/
namespace MSSC.Covering
open Mixed
variable {n : Nat}

def complement (C : Index n) : Index n :=
  mask (fun i => !C.val.testBit i.val)

theorem complement_bit (C : Index n) (i : Fin n) :
    (complement C).val.testBit i.val = !C.val.testBit i.val := mask_bit _ _

theorem complement_complement (C : Index n) : complement (complement C) = C := by
  apply index_ext
  intro i
  rw [complement_bit,complement_bit,Bool.not_not]

def classMask (w : Word n) (j : Tint) : Index n :=
  mask (fun i => decide (w i = j))

theorem classMask_bit (w : Word n) (j : Tint) (i : Fin n) :
    (classMask w j).val.testBit i.val = true ↔ w i = j := by
  rw [classMask,mask_bit,decide_eq_true_eq]

theorem classMask_zero {c : Cut n} (hc : Legal c) :
    classMask (encode c) 0 = c.2 := by
  rw [← decode_encode hc,encode_decode]
  rfl

theorem classMask_one {c : Cut n} (hc : Legal c) :
    classMask (encode c) 1 = other c.1 c.2 := by
  rw [← decode_encode hc,encode_decode,other_decode]
  rfl

theorem classMask_two {c : Cut n} (hc : Legal c) :
    classMask (encode c) 2 = complement c.1 := by
  apply index_ext
  intro i
  rw [Bool.eq_iff_iff,classMask_bit,encode_two hc,complement_bit,Bool.not_eq_true']

/-- The reordered cut stores T and L. Its remaining input is R = T ∖ L. -/
def roleCut (r : Roles) (c : Cut n) : Cut n := decode fun i => r.tof (encode c i)

theorem roleCut_legal (r : Roles) (c : Cut n) : Legal (roleCut r c) :=
  legal_decode _

theorem roleCut_reverse (r : Roles) {c : Cut n} (hc : Legal c) :
    roleCut r.reverse (roleCut r c) = c := by
  simp only [roleCut,encode_decode,Roles.reverse,Roles.left,decode_encode hc]

theorem roleCut_mask (r : Roles) (c : Cut n) (j : Tint) :
    classMask (encode (roleCut r c)) j = classMask (encode c) (r.inv j) := by
  apply index_ext
  intro i
  rw [Bool.eq_iff_iff,classMask_bit,classMask_bit,roleCut,encode_decode]
  constructor
  · intro h
    rw [← h,r.left]
  · intro h
    rw [h,r.right]

theorem roleCut_left (r : Roles) (c : Cut n) :
    (roleCut r c).2 = classMask (encode c) (r.inv 0) :=
  (classMask_zero (roleCut_legal r c)).symm.trans (roleCut_mask r c 0)

theorem roleCut_right (r : Roles) (c : Cut n) :
    other (roleCut r c).1 (roleCut r c).2 = classMask (encode c) (r.inv 1) :=
  (classMask_one (roleCut_legal r c)).symm.trans (roleCut_mask r c 1)

theorem roleCut_third (r : Roles) (c : Cut n) :
    complement (roleCut r c).1 = classMask (encode c) (r.inv 2) :=
  (classMask_two (roleCut_legal r c)).symm.trans (roleCut_mask r c 2)

/-- Recover the original output from the class assigned to original role 2
(the third role in the paper). -/
theorem roleCut_output (r : Roles) {c : Cut n} (hc : Legal c) :
    complement (classMask (encode (roleCut r c)) (r.tof 2)) = c.1 := by
  rw [roleCut_mask,r.left,classMask_two hc,complement_complement]

theorem roleCut_add (r : Roles) (c : Cut n) :
    (roleCut r c).2.val + (other (roleCut r c).1 (roleCut r c).2).val =
    (roleCut r c).1.val := by
  unfold roleCut
  rw [other_decode,← decode_add]

private theorem perm_int_sum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem Roles.sum_inv (r : Roles) (v : Tint → Int) :
    v (r.inv 0) + v (r.inv 1) + v (r.inv 2) = v 0 + v 1 + v 2 := by
  have p := perm_int_sum (r.reverse.perm.map v)
  simpa only [reverse,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,Int.add_assoc] using p

theorem roleCut_sum (r : Roles) {c : Cut n} (hc : Legal c) (v : Tint → Table n) :
    let d := roleCut r c
    v (r.inv 0) d.2 + v (r.inv 1) (other d.1 d.2) + v (r.inv 2) (complement d.1) =
      v 0 c.2 + v 1 (other c.1 c.2) + v 2 (complement c.1) := by
  dsimp only
  rw [roleCut_right,roleCut_left,roleCut_third]
  have p := r.sum_inv (fun i => v i (classMask (encode c) i))
  rw [classMask_zero hc,classMask_one hc,classMask_two hc] at p
  exact p

variable (β : Nat) (f g : Table n) (k : Nat) (h : Table n)

def roleValue : Tint → Table n
  | 0 => prefixValue (signedDigits β f) k
  | 1 => prefixValue (signedDigits β g) k
  | 2 => fun C => -h (complement C)

def roleBit : Tint → Table n
  | 0 => signedDigits β f k
  | 1 => signedDigits β g k
  | 2 => fun _ => 0

theorem prefix_other (s a : Index n) :
    prefixValue (signedDigits β g) k (other s a) = prefixValue (right β g s) k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixValue,prefixValue,ih]
    rfl

def roleX (r : Roles) : Table n := roleValue β f g k h (r.inv 0)
def roleY (r : Roles) : Table n := roleValue β f g k h (r.inv 1)
def roleZ (r : Roles) : Table n :=
  fun T => -roleValue β f g k h (r.inv 2) (complement T)

def roleResidual (r : Roles) (L R T : Index n) : Int :=
  roleX β f g k h r L + roleY β f g k h r R - roleZ β f g k h r T

def roleTags (r : Roles) (L R T : Index n) : Int :=
  roleBit β f g k (r.inv 0) L + roleBit β f g k (r.inv 1) R +
    roleBit β f g k (r.inv 2) (complement T)

theorem roleResidual_eq (r : Roles) {c : Cut n} (hc : Legal c) :
    let d := roleCut r c
    roleResidual β f g k h r d.2 (other d.1 d.2) d.1 = residual β f g k h c := by
  dsimp only [roleResidual,roleX,roleY,roleZ]
  rw [Int.sub_eq_add_neg,Int.neg_neg,roleCut_sum r hc]
  change prefixValue (signedDigits β f) k c.2 +
    prefixValue (signedDigits β g) k (other c.1 c.2) + -h (complement (complement c.1)) = _
  rw [complement_complement,prefix_other,← Int.sub_eq_add_neg]
  rfl

theorem roleTags_eq (r : Roles) {c : Cut n} (hc : Legal c) :
    let d := roleCut r c
    roleTags β f g k r d.2 (other d.1 d.2) d.1 = tags β f g k c.1 c.2 := by
  dsimp only [roleTags]
  rw [roleCut_sum r hc]
  change signedDigits β f k c.2 + signedDigits β g k (other c.1 c.2) + 0 = _
  rw [Int.add_zero]
  rfl

/-- Add the mask of the actual argument of each axis. -/
def shiftedValue (v : Table n) (C : Index n) : Int :=
  v C + 2^(β+5) * (C.val : Int)

def shiftedResidual (r : Roles) (L R T : Index n) : Int :=
  shiftedValue β (roleX β f g k h r) L + shiftedValue β (roleY β f g k h r) R -
    shiftedValue β (roleZ β f g k h r) T

theorem shiftedResidual_eq (r : Roles) (L R T : Index n) :
    shiftedResidual β f g k h r L R T = roleResidual β f g k h r L R T +
      2^(β+5) * ((L.val : Int) + R.val - T.val) := by
  unfold shiftedResidual shiftedValue roleResidual
  rw [Int.mul_sub,Int.mul_add]
  omega

/-- Cancelling any common contribution to the two mask totals leaves
just the difference of the two prefix masks. -/
theorem shiftedResidual_pair (r : Roles) (L R T : Index n) {E I : Nat}
    (pairing : L.val + R.val + I = T.val + E) :
    shiftedResidual β f g k h r L R T = roleResidual β f g k h r L R T +
      2^(β+5) * ((E : Int) - I) := by
  rw [shiftedResidual_eq, show (L.val : Int) + R.val - T.val = (E : Int) - I by omega]

theorem shiftedResidual_legal (r : Roles) {c : Cut n} (hc : Legal c) :
    let d := roleCut r c
    shiftedResidual β f g k h r d.2 (other d.1 d.2) d.1 = residual β f g k h c := by
  dsimp only
  rw [shiftedResidual_eq,← Int.natCast_add,roleCut_add,Int.sub_self,Int.mul_zero,Int.add_zero]
  exact roleResidual_eq β f g k h r hc

/-- Mixed.Form asks for an identity on every pair of indices. Extend
the three local functions to invalid pairs using the ordinary input
form there. Only the local functions are used on legal pairs. -/
def axisForm (r : Roles) (X Y Z : Table n)
    (ok : ∀ c : Cut n, Legal c →
      let d := roleCut r c
      X d.2 + Y (other d.1 d.2) - Z d.1 = residual β f g k h c) :
    Form (residual β f g k h) :=
  let ordinary := Greedy.inputForm β f g k (residual β f g k h)
  { x := fun c => if Valid c.1 c.2 then X (roleCut r c).2 else ordinary.x c
    y := fun c => if Valid c.1 c.2 then
        Y (other (roleCut r c).1 (roleCut r c).2) else ordinary.y c
    z := fun c => if Valid c.1 c.2 then Z (roleCut r c).1 else ordinary.z c
    eq := by
      intro c
      by_cases hc : Valid c.1 c.2
      · simp only [ite_eq_left hc]
        exact ok c hc
      · simp only [ite_eq_right hc]
        exact ordinary.eq c }

theorem axisForm_legal (r : Roles) (X Y Z : Table n)
    (ok : ∀ c : Cut n, Legal c →
      let d := roleCut r c
      X d.2 + Y (other d.1 d.2) - Z d.1 = residual β f g k h c)
    {c : Cut n} (hc : Legal c) :
    let d := roleCut r c
    let w := axisForm β f g k h r X Y Z ok
    w.x c = X d.2 ∧ w.y c = Y (other d.1 d.2) ∧ w.z c = Z d.1 := by
  change Valid c.1 c.2 at hc
  simp [axisForm,hc]

def roleInputForm (r : Roles) : Form (residual β f g k h) :=
  axisForm β f g k h r (roleX β f g k h r) (roleY β f g k h r) (roleZ β f g k h r)
    (fun _ hc => roleResidual_eq β f g k h r hc)

def shiftedInputForm (r : Roles) : Form (residual β f g k h) :=
  axisForm β f g k h r (shiftedValue β (roleX β f g k h r))
    (shiftedValue β (roleY β f g k h r)) (shiftedValue β (roleZ β f g k h r))
    (fun _ hc => shiftedResidual_legal β f g k h r hc)

end MSSC.Covering
