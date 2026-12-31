import MSSC.ButterflyLayout
import MSSC.UnionProduct
import MSSC.Convolution

/-!
The leading branch of a cube selects the most significant bit. The
contiguous memory offset therefore gives the subset index directly.
On disjoint operands the union offset is their sum without carries.
-/
namespace MSSC.RAM.Flow.Butterfly
open Suffix
variable {n : Nat}

def ix (a : Mask.Addr n) : Index n := ⟨offset a,offset_lt a⟩

theorem ix_injective {a b : Mask.Addr n} (h : ix a = ix b) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x a ih =>
    cases b with
    | cons y b =>
      have eq : offset (.cons x a) = offset (.cons y b) := congrArg Fin.val h
      have lo := offset_lt a
      have hi := offset_lt b
      cases x <;> cases y <;> simp only [offset] at eq
      · exact congrArg (Mask.Addr.cons false) (ih (Fin.ext eq))
      · omega
      · omega
      · exact congrArg (Mask.Addr.cons true) (ih (Fin.ext (Nat.add_left_cancel eq)))

theorem ix_surjective (i : Index n) : ∃ a, ix a = i := by
  obtain ⟨a,ha⟩ := offset_surj i.isLt
  exact ⟨a,Fin.ext ha⟩

private theorem bit_high (x : Bool) (a : Mask.Addr n) :
    (offset (.cons x a)).testBit n = x := by
  cases x with
  | false => exact Nat.testBit_lt_two_pow (offset_lt a)
  | true => rw [offset,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (offset_lt a)]; rfl

private theorem bit_low (x : Bool) (a : Mask.Addr n) {j : Nat} (hj : j < n) :
    (offset (.cons x a)).testBit j = (offset a).testBit j := by
  cases x with
  | false => rfl
  | true => exact Nat.testBit_two_pow_add_gt hj _

private theorem valid_bits (a s : Mask.Addr n) :
    Valid (ix s) (ix a) ↔ ∀ j, j < n →
      (offset a).testBit j = true → (offset s).testBit j = true := by
  change offset a &&& offset s = offset a ↔ _
  constructor
  · intro eq j _ ha
    have e := congrArg (fun m : Nat => m.testBit j) eq
    simpa only [Nat.testBit_and,ha,Bool.true_and] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j < n
    · cases ha : (offset a).testBit j with
      | false => rfl
      | true => rw [h j hj ha]; rfl
    · have small := Nat.lt_of_lt_of_le (offset_lt a)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj))
      rw [Nat.testBit_lt_two_pow small]
      rfl

theorem subset_valid (a s : Mask.Addr n) : subset a s = true ↔ Valid (ix s) (ix a) := by
  induction a with
  | nil => cases s; simp [valid_bits,subset]
  | @cons n x a ih =>
    cases s with
    | cons y s =>
      rw [subset_cons,ih,valid_bits,valid_bits]
      constructor
      · rintro ⟨top,low⟩ j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
        · rw [bit_high,bit_high]; exact top
        · rw [bit_low _ _ lt,bit_low _ _ lt]; exact low j lt
      · intro h
        constructor
        · simpa only [bit_high] using h n (Nat.lt_succ_self _)
        · intro j hj
          simpa only [bit_low _ _ hj] using h j (Nat.lt_succ_of_lt hj)

theorem offset_add (a b : Mask.Addr n) (hd : disjoint a b = true) :
    offset (union a b) = offset a + offset b := by
  induction a with
  | nil => cases b; rfl
  | cons x a ih =>
    cases b with
    | cons y b =>
      cases x <;> cases y <;> simp [disjoint] at hd
      all_goals simp [union,offset,ih _ hd,Nat.add_assoc,Nat.add_left_comm]

private theorem subset_complement (a s : Mask.Addr n) (h : subset a s = true) :
    ∃ b, s = union a b ∧ disjoint a b = true := by
  induction a with
  | nil => cases s; exact ⟨.nil,rfl,rfl⟩
  | cons x a ih =>
    cases s with
    | cons y s =>
      obtain ⟨top,low⟩ := (subset_cons x y a s).mp h
      obtain ⟨b,rfl,dis⟩ := ih s low
      refine ⟨.cons (y && !x) b,?_⟩
      cases x <;> cases y <;> simp_all [union,disjoint]

theorem mask_cut (a b s : Mask.Addr n) :
    s = union a b ∧ disjoint a b = true ↔
      Valid (ix s) (ix a) ∧ ix b = other (ix s) (ix a) := by
  constructor
  · rintro ⟨rfl,hd⟩
    constructor
    · apply (subset_valid ..).mp
      clear hd
      induction a with
      | nil => cases b; rfl
      | cons x a ih =>
        cases b with
        | cons y b => cases x <;> simp [union,subset,ih]
    · apply Fin.ext
      change offset b = offset (union a b) - offset a
      rw [offset_add _ _ hd,Nat.add_sub_cancel_left]
  · rintro ⟨ha,hb⟩
    obtain ⟨c,rfl,hd⟩ := subset_complement _ _ ((subset_valid ..).mpr ha)
    have same : b = c := by
      apply ix_injective
      rw [hb]
      apply Fin.ext
      change offset (union a c) - offset a = offset c
      rw [offset_add _ _ hd,Nat.add_sub_cancel_left]
    rw [same]
    exact ⟨rfl,hd⟩

end MSSC.RAM.Flow.Butterfly
