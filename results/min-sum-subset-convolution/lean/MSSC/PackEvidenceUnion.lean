import MSSC.PackEvidenceBank
import MSSC.JoinBits

/-! Match a cell of the layer algorithm with the ordered cut of
the prefix algorithm, including masks with an empty side. -/
namespace MSSC.Edition2.Evidence
open Covering MSSC.Edition2.Suffix

variable {n : Nat} (x y z : Index n)

private theorem bit_one (x : Index n) (i : Fin n) :
    bitsOf x i = true ↔ cell x.val i.val = 1 := by
  rw [bitsOf,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,cell]

private theorem bound (x i : Nat) : cell x i < 2 := Nat.mod_lt _ (by decide)

theorem union_iff :
    Union n x.val y.val z.val ↔ Valid z x ∧ other z x = y := by
  constructor
  · intro h
    have legal : Valid z x := by
      apply (Join.valid_bits _ _).mpr
      intro i hi
      rw [bit_one] at hi ⊢
      have := h i.val i.isLt
      have := bound z.val i.val
      omega
    refine ⟨legal,index_ext fun i => ?_⟩
    change bitsOf (other z x) i = bitsOf y i
    rw [Join.other_bit legal,Bool.eq_iff_iff,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,bit_one,bit_one,bit_one]
    have := h i.val i.isLt
    have := bound z.val i.val
    omega
  · rintro ⟨hz,rfl⟩ j hj
    let i : Fin n := ⟨j,hj⟩
    have lt : cell x.val j = 1 → cell z.val j = 1 :=
      fun u => (bit_one z i).mp ((Join.valid_bits z x).mp hz i ((bit_one x i).mpr u))
    have ho : bitsOf (other z x) i = true ↔ bitsOf z i = true ∧ ¬ bitsOf x i = true := by
      rw [Join.other_bit hz,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]
    simp only [bit_one,i] at ho
    have := bound x.val j
    have := bound z.val j
    have := bound (other z x).val j
    omega

end MSSC.Edition2.Evidence
