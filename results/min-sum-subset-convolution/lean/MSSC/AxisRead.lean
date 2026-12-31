import MSSC.AxisMode

/-! Source addresses for the six signed roles, including the cursor
after the final iteration. Only actual reads require an index below
the table length. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {β k i : Nat} {m : Mem}

private theorem cases_tint (j : Tint) : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide

theorem pointer_bounds (n : Nat) (j : Tint) (rev : Bool) (hi : i ≤ 2^n) :
    64 ≤ pointer n j rev i ∧ pointer n j rev i ≤ 132*2^n := by
  have := Nat.two_pow_pos n
  rcases cases_tint j with rfl|rfl|rfl <;> cases rev <;>
    simp only [pointer,coeff,bias,stride] <;> omega

theorem pointer_lt (n : Nat) (j : Tint) (rev : Bool) (hi : i < 2^n) :
    64 ≤ pointer n j rev i ∧ pointer n j rev i < 132*2^n := by
  refine ⟨(pointer_bounds n j rev (Nat.le_of_lt hi)).1,?_⟩
  rcases cases_tint j with rfl|rfl|rfl <;> cases rev <;>
    simp only [pointer,coeff,bias,stride] <;> omega

theorem pointer_cast (n : Nat) (j : Tint) (rev : Bool) (hi : i ≤ 2^n) :
    (pointer n j rev i : Int) =
      ↑(coeff j rev * 2^n : Nat) + bias j rev + stride j rev * i := by
  have lo := (pointer_bounds n j rev hi).1
  unfold pointer at *
  exact Int.toNat_of_nonneg (by omega)

theorem pointer_next (n : Nat) (j : Tint) (rev : Bool) (hi : i < 2^n) :
    (pointer n j rev i : Int) + stride j rev = ↑(pointer n j rev (i+1)) := by
  rw [pointer_cast n j rev (Nat.le_of_lt hi),pointer_cast n j rev (i:=i+1) hi,
    Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,Int.add_assoc]

theorem pointer_start (n : Nat) (j : Tint) (rev : Bool) :
    ↑(coeff j rev * 2^n : Nat) + bias j rev = ↑(pointer n j rev 0) := by
  rw [pointer_cast n j rev (Nat.zero_le _)]
  simp

variable {n : Nat} {f g : Table n}

private def raw (β : Nat) (f g : Table n) (k : Nat) (m : Mem) : Tint → Table n
  | 0 => Scale.word β k f
  | 1 => Scale.word β k g
  | 2 => fun i => minima n m (complement i)

private theorem read_raw (scaled : Scale.Scaled β k f g m)
    (j : Tint) (rev : Bool) (x : Index n) :
    m (pointer n j rev x.val) = raw β f g k m j (if rev then complement x else x) := by
  have hi := x.isLt
  have addr (b : Nat)
      (eq : ↑(coeff j rev * 2^n : Nat) + bias j rev + stride j rev * x.val = (b:Int)) :
      pointer n j rev x.val = b :=
    Int.natCast_inj.mp ((pointer_cast n j rev (Nat.le_of_lt hi)).trans eq)
  rcases cases_tint j with rfl|rfl|rfl <;> cases rev <;> simp only [raw,ite_true,Bool.false_eq_true,ite_false]
  · rw [←scaled.lword]
    apply congrArg m
    apply addr
    simp only [coeff,bias,stride,Scale.start,Pack.base]
    omega
  · rw [←scaled.lword]
    apply congrArg m
    apply addr
    simp only [coeff,bias,stride,Scale.start,Pack.base,complement_val]
    omega
  · rw [←scaled.rword]
    apply congrArg m
    apply addr
    simp only [coeff,bias,stride,Scale.start,Pack.base]
    omega
  · rw [←scaled.rword]
    apply congrArg m
    apply addr
    simp only [coeff,bias,stride,Scale.start,Pack.base,complement_val]
    omega
  · unfold minima
    apply congrArg m
    apply addr
    simp only [coeff,bias,stride,recordAddr,complement_val]
    omega
  · rw [complement_complement,minima]
    apply congrArg m
    apply addr
    simp only [coeff,bias,stride,recordAddr]
    omega

private theorem decode_raw (β : Nat) (f g : Table n) (k : Nat) (m : Mem)
    (j : Tint) (rev : Bool) (x : Index n) :
    raw β f g k m j (if rev then complement x else x) / divisor j * sign j rev =
      axis β f g k (minima n m) j rev x := by
  rcases cases_tint j with rfl|rfl|rfl <;> cases rev <;>
    simp [raw,divisor,sign,stride,axis,roleValue,(Scale.word_parts _ _ _ _).1,Refine.pref]

theorem read_axis (scaled : Scale.Scaled β k f g m) (hk : k ≤ β)
    (j : Tint) (rev : Bool) (i : Index n) :
    let L := m (pointer n j rev i.val)
    L / divisor j * sign j rev = axis β f g k (minima n m) j rev i ∧
    L.natAbs ≤ 2^(β+2) ∧ (L / divisor j).natAbs ≤ 2^(β+2) := by
  dsimp only
  rw [read_raw scaled]
  refine ⟨decode_raw ..,?_⟩
  let x := if rev then complement i else i
  have small : (raw β f g k m j x).natAbs ≤ 2^(β+2) := by
    rcases cases_tint j with rfl|rfl|rfl
    · exact word_bound hk f x
    · exact word_bound hk g x
    · have h := minima_bound scaled hk (complement x)
      rw [show (2:Int)^(β+2) = ↑((2:Nat)^(β+2)) by rw [Int.natCast_pow]; rfl] at h
      change (minima n m (complement x)).natAbs ≤ _
      omega
  refine ⟨small,?_⟩
  change (raw β f g k m j x / divisor j).natAbs ≤ _
  unfold divisor
  split <;> omega

end MSSC.RAM.Flow.AxisK
