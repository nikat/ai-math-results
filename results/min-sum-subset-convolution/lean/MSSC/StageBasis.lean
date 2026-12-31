import MSSC.BundleCore

/-! Expand the chosen split's generator tape and prepare the address
scan. This step does not inspect the accumulator at x+2. -/
namespace MSSC.RAM.Flow.StageK
open Covering CellSumK

variable {n H W x j a b C : Nat} {m : Mem}

def zeroOne := Cmd.seq (.op (.literal 2 0)) (.op (.literal 3 1))

private theorem zeroOne_eval (regs : Addr H W 3) (v : Mem) :
    ∃ t, Eval H W zeroOne v t 2 ∧ t 2 = 0 ∧ t 3 = 1 ∧
      (∀ i, i ≠ 2 → i ≠ 3 → t i = v i) := by
  let u := write v 2 0
  have z : Eval H W (.op (.literal 2 0)) v u 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=0) (by decide)).data)
  have o : Eval H W (.op (.literal 3 1)) u (write u 3 1) 1 :=
    .op (.literal regs (regs.down (j:=1) (by decide)).data)
  refine ⟨_,z.seq o,by simp [u,write],write_same ..,?_⟩
  intro i h₂ h₃
  simp [u,write,h₂,h₃]

def init (j : Nat) := Cmd.seq (ScoreK.readMap j) (.seq ShiftK.expandAll zeroOne)

theorem init_eval (D : MapSpec n) (ptr : m 49 = x) (dim : m 0 = n) (one : m 3 = 1)
    (src : ScoreK.params m x j a D.bits b C) (read : QuotaK.Tape m a (ShiftK.basis D))
    (bits : 2*n+7 ≤ W) (cap : Data W (C : Int))
    (lo : 135*2^n ≤ a) (mid : a+D.bits ≤ b) (sep : b+2^D.bits ≤ x-ScoreK.offset j-3)
    (last : Addr H W x) :
    ∃ t, Eval H W (init j) m t (ShiftK.tableCost n D.bits+17) ∧ t 2 = 0 ∧ t 3 = 1 ∧
      QuotaK.Tape t b (maskTable D) ∧ t (x-3) = ↑(2^D.bits : Nat) ∧ t (x-2) = b ∧
      (∀ i, QuotaK.retained i → i ≠ 55 → i ≠ x-3 → i ≠ x-2 →
        i < b ∨ b+2^D.bits ≤ i → t i = m i) := by
  have N := Nat.two_pow_pos n
  have M := Nat.two_pow_pos D.bits
  obtain ⟨u,load,start,len,dst,_,keep⟩ := ScoreK.readMap_eval ptr one src (by omega) last
    (last.down (by omega)).data (last.down (by omega)).data (last.down (by omega)).data cap
  have same (i : Nat) (hi : QuotaK.retained i) (ne : i ≠ 55) : u i = m i := by
    unfold QuotaK.retained at hi
    exact keep i (by omega) (by omega) (by omega) (by omega) ne
  have tape : QuotaK.Tape u a (ShiftK.basis D) :=
    QuotaK.tape_congr read (fun i hi _ => same i (by unfold QuotaK.retained; omega) (by omega))
  obtain ⟨v,build,values,num,base,hold⟩ := ShiftK.basis_eval D
    ((same 0 (by decide) (by decide)).trans dim) start len dst tape
    (by omega) mid (last.down (by omega)) bits
  have addr : v 49 = x := (hold 49 (by decide) (by omega)).trans
    ((same 49 (by decide) (by decide)).trans ptr)
  obtain ⟨w,header,count,cursor,fr⟩ := ShiftK.header_eval addr base num (by omega) (by omega) last
  obtain ⟨t,reset,z,o,save⟩ := zeroOne_eval (last.down (by omega)) w
  rw [show ShiftK.tableCost n D.bits+17 = 9+((ShiftK.tableCost n D.bits+6)+2) by omega]
  refine ⟨_,load.seq ((build.seq header).seq reset),z,o,QuotaK.tape_congr values ?_,
    (save _ (by omega) (by omega)).trans count,(save _ (by omega) (by omega)).trans cursor,?_⟩
  · intro i hi top
    rw [maskTable_length] at top
    exact (save i (by omega) (by omega)).trans (fr i (by omega) (by omega) (by omega))
  · intro i hi ne h₃ h₂ away
    refine Eq.trans ?_ ((hold i hi away).trans (same i hi ne))
    unfold QuotaK.retained at hi
    exact (save i (by omega) (by omega)).trans (fr i (by omega) h₃ h₂)

end MSSC.RAM.Flow.StageK
