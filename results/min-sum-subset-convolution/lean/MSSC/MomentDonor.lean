import MSSC.MomentCell

/-! A report carries the target and the right operand. The current
address supplies a mask. Removing its right-operand bits before XOR
reconstructs the first input of the moving event. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join

variable {n H W : Nat} {m : Mem} {T J : Index n} {D : MapSpec n} {u : Mask.Addr D.bits}

theorem donor_val (D : MapSpec n) (u : Mask.Addr D.bits) (T J : Index n) :
    (donor D u (T,J)).val =
      (other T J).val ^^^ ((mask (D.D u)).val &&& (complement J).val) := by
  let z : Index n := ⟨_,Nat.xor_lt_two_pow (other T J).isLt
    (Nat.and_lt_two_pow (mask (D.D u)).val (complement J).isLt)⟩
  suffices donor D u (T,J) = z from congrArg Fin.val this
  apply index_ext
  intro i
  simp only [donor,MapSpec.first,mask_bit,Mask.shift,Mask.shiftBit,bitsOf,z,Nat.testBit_xor,
    Nat.testBit_and,complement_bit]
  have aux (a b c : Bool) : (if b then a else Mask.addBit c a) = (a ^^ (c && !b)) := by
    cases a <;> cases b <;> cases c <;> rfl
  apply aux

private def xorSetup : Cmd :=
  .seq (.op (.sub 4 22 7)) (.op (.add 5 6 2))

private theorem xorSetup_eval {v : Nat} (zero : m 2 = 0) (target : m 22 = T.val)
    (right : m 7 = J.val) (masked : m 6 = v) (valid : Valid T J)
    (hv : v < 2^n) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W xorSetup m t 2 ∧ t 4 = (other T J).val ∧ t 5 = v ∧
      (∀ j, j ≠ 4 → j ≠ 5 → t j = m j) := by
  have le : J.val ≤ T.val := Nat.le_trans (Nat.le_of_eq valid.symm) Nat.and_le_right
  have fit (x : Nat) (hx : x < 2^n) : Data W (x : Int) := ShiftK.fit (by omega) (Nat.le_of_lt hx)
  let s := write m 4 (other T J).val
  have e₁ := Eval.binary .sub (m:=m) (regs.down (j:=4) (by decide)) (regs.down (j:=22) (by decide))
    (regs.down (j:=7) (by decide)) (fit _ (other T J).isLt)
    (by simp [Bin.apply,target,right,other,Int.natCast_sub le])
  have e₂ := Eval.binary .add (m:=s) (regs.down (j:=5) (by decide)) (regs.down (j:=6) (by decide))
    (regs.down (j:=2) (by decide)) (fit _ hv) (by simp [s,write,zero,masked,Bin.apply])
  exact ⟨_,e₁.seq e₂,by simp [s,write],write_same ..,fun _ a b => by simp [s,write,a,b]⟩

def reconstruct : Cmd :=
  .seq ShapeK.land (.seq xorSetup ShiftK.xorMasks)

theorem reconstruct_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (action : m 4 = (mask (D.D u)).val) (outside : m 5 = (complement J).val)
    (target : m 22 = T.val) (right : m 7 = J.val) (valid : Valid T J)
    (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W reconstruct m t (30*n+13) ∧ t 6 = (donor D u (T,J)).val ∧
      (∀ j, (j < 4 ∨ 6 < j) → (j < 11 ∨ 20 < j) → t j = m j) := by
  obtain ⟨s,ev,out,keep⟩ := ShapeK.land_eval dim zero one two action outside
    (mask (D.D u)).isLt (complement J).isLt bits regs
  have small := Nat.and_lt_two_pow (mask (D.D u)).val (complement J).isLt
  obtain ⟨v,run,left,maskVal,save⟩ := xorSetup_eval ((keep _ (by decide) (by decide)).trans zero)
    ((keep _ (by decide) (by decide)).trans target) ((keep _ (by decide) (by decide)).trans right)
    out valid small bits regs
  have stable (j : Nat) (hj : j < 4 ∨ 6 < j) (away : j < 11 ∨ 20 < j) :=
    (save j (by omega) (by omega)).trans (keep j (by omega) away)
  obtain ⟨t,go,res,fr⟩ := ShiftK.xorMasks_eval ((stable _ (by decide) (by decide)).trans dim)
    ((stable _ (by decide) (by decide)).trans zero) ((stable _ (by decide) (by decide)).trans one)
    ((stable _ (by decide) (by decide)).trans two) left maskVal (other T J).isLt small bits regs
  rw [donor_val,show 30*n+13 = 15*n+4+(2+(15*n+7)) by omega]
  exact ⟨_,ev.seq (run.seq go),res,fun j hj away => (fr j (by omega) away).trans (stable j hj away)⟩

end MSSC.RAM.Flow.MomentK
