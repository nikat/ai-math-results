import MSSC.ChooseMass
import MSSC.FlowStep
import MSSC.KronWidth

/-! Compute the radix of a fixed-weight class. For a feasible quota,
start on row r-h in column zero, then advance one row and one column
per iteration. Each division is exact by the binomial recurrence.
An infeasible quota returns zero before entering the loop. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n r h s i j : Nat} {m : Mem}

private def radixStep : Cmd :=
  .seq (.op (.add 14 14 3))
  (.seq (.op (.add 15 15 3))
  (.seq (.op (.mul 13 13 14))
  (.seq (.op (.div 13 13 15))
        (.op (.sub 16 16 3)))))

private def radixLoop := Cmd.loop 16 2 radixStep

private def feasible : Cmd :=
  .seq (.op (.sub 14 11 12))
  (.seq (.op (.literal 13 1))
  (.seq (.op (.literal 15 0))
  (.seq (.op (.add 16 12 2)) radixLoop)))

def radix : Cmd :=
  .seq (.op (.sub 14 12 11))
    (.branch 14 2 (.op (.literal 13 0)) feasible)

def radixCost (r h : Nat) := if r < h then 4 else 7*h+7

theorem radixCost_le (r h : Nat) : radixCost r h ≤ 7*r+7 := by
  unfold radixCost
  split <;> omega

private theorem small_num {x : Nat} (lt : x ≤ n) (bits : 2*n+5 ≤ W) :
    Data W (x : Int) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self x) 2) (by omega)

private theorem radixLoop_eval (zero : m 2 = 0) (one : m 3 = 1)
    (acc : m 13 = ways s i) (row : m 14 = s) (col : m 15 = i) (left : m 16 = j)
    (valid : i ≤ s) (size : s+j ≤ n) (bits : 2*n+5 ≤ W) (regs : Addr H W 80) :
    ∃ t, Eval H W radixLoop m t (7*j+1) ∧ t 13 = ways (s+j) (i+j) ∧
      (∀ z, z < 13 ∨ 16 < z → t z = m z) := by
  have reg (z : Nat) (hz : z ≤ 16) : Addr H W z := regs.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₁₄ := reg 14 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₁₆ := reg 16 (by decide)
  induction j generalizing m s i with
  | zero => exact ⟨m,.done r₁₆ (by omega),acc,fun _ _ => rfl⟩
  | succ j ih =>
    have src : ways s i ≤ 2^n :=
      Nat.le_trans (ways_le s i) (Nat.pow_le_pow_right (by decide) (by omega))
    have factor : s+1 ≤ 2^n :=
      Nat.le_trans (by omega : s+1 ≤ n) (Nat.le_of_lt Nat.lt_two_pow_self)
    have prod : ways s i * (s+1) ≤ 2^(2*n) := by
      rw [Nat.two_mul,Nat.pow_add]
      exact Nat.mul_le_mul src factor
    have step : ways (s+1) (i+1) ≤ 2^n :=
      Nat.le_trans (ways_le _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    have exactDiv : ways s i * (s+1) / (i+1) = ways (s+1) (i+1) := by
      rw [←take_mul_succ,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    have mulFit : Data W ↑(ways s i * (s+1) : Nat) :=
      Nat.le_trans (Kron.width_of_pow (m:=2*n) (by rw [Int.natAbs_natCast]; exact prod)) (by omega)
    have divFit : Data W (ways (s+1) (i+1) : Int) :=
      Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using step)) (by omega)
    let a := write m 14 (s+1 : Nat)
    let b := write a 15 (i+1 : Nat)
    let c := write b 13 (ways s i * (s+1) : Nat)
    let d := write c 13 (ways (s+1) (i+1))
    let e := write d 16 j
    have e₁ := Eval.binary .add (m:=m) r₁₄ r₁₄ r₃ (small_num (x:=s+1) (by omega) bits)
      (by simp [Bin.apply,row,one])
    have e₂ := Eval.binary .add (m:=a) r₁₅ r₁₅ r₃ (small_num (x:=i+1) (by omega) bits)
      (by simp [Bin.apply,a,write,col,one])
    have e₃ := Eval.binary .mul (m:=b) r₁₃ r₁₃ r₁₄ mulFit
      (by simp [Bin.apply,b,a,write,acc])
    have e₄ := Eval.binary .div (m:=c) r₁₃ r₁₃ r₁₅ divFit
      (by rw [Bin.apply,← exactDiv,Int.natCast_ediv]; rfl)
    have e₅ := Eval.binary .sub (m:=d) r₁₆ r₁₆ r₃ (small_num (x:=j) (by omega) bits)
      (by simp [Bin.apply,d,c,b,a,write,left,one])
    have same (z : Nat) (hz : z < 13 ∨ 16 < z) : e z = m z := by
      simp [e,d,c,b,a,write,show z ≠ 13 by omega,show z ≠ 14 by omega,
        show z ≠ 15 by omega,show z ≠ 16 by omega]
    have ez := (same 2 (by decide)).trans zero
    obtain ⟨t,tail,result,save⟩ := ih (s:=s+1) (i:=i+1) ez ((same 3 (by decide)).trans one)
      (by simp [e,d,write]) (by simp [e,d,c,b,a,write]) (by simp [e,d,c,b,write])
      (write_same ..) (by omega) (by omega)
    rw [show 7*(j+1)+1 = 1+5+1+(7*j+1) by omega,
      show s+(j+1)=s+1+j by omega,show i+(j+1)=i+1+j by omega]
    exact ⟨_,.again r₁₆ (by omega) (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))))
      (reg 2 (by decide)) (Int.le_of_eq ez) tail,result,
      fun z hz => (save _ hz).trans (same _ hz)⟩

private theorem feasible_eval (zero : m 2 = 0) (one : m 3 = 1)
    (row : m 11 = r) (col : m 12 = h) (valid : h ≤ r) (size : r ≤ n)
    (bits : 2*n+5 ≤ W) (regs : Addr H W 80) :
    ∃ t, Eval H W feasible m t (7*h+5) ∧ t 13 = ways r h ∧
      (∀ z, z < 13 ∨ 16 < z → t z = m z) := by
  have reg (z : Nat) (hz : z ≤ 16) : Addr H W z := regs.down (by omega)
  have r₁₂ := reg 12 (by decide)
  let a := write m 14 (r-h : Nat)
  let b := write a 13 1
  let c := write b 15 0
  let d := write c 16 h
  have e₁ := Eval.binary .sub (m:=m) (reg 14 (by decide)) (reg 11 (by decide)) r₁₂
    (small_num (x:=r-h) (by omega) bits) (by rw [Bin.apply,row,col,Int.natCast_sub valid])
  have e₂ : Eval H W (.op (.literal 13 1)) a b 1 :=
    .op (.literal (reg 13 (by decide)) (reg 1 (by decide)).data)
  have e₃ : Eval H W (.op (.literal 15 0)) b c 1 :=
    .op (.literal (reg 15 (by decide)) (reg 0 (by decide)).data)
  have e₄ := Eval.binary .add (m:=c) (reg 16 (by decide)) r₁₂ (reg 2 (by decide))
    (small_num (x:=h) (by omega) bits) (by simp [Bin.apply,c,b,a,write,col,zero])
  have same (z : Nat) (hz : z < 13 ∨ 16 < z) : d z = m z := by
    simp [d,c,b,a,write,show z ≠ 13 by omega,show z ≠ 14 by omega,
      show z ≠ 15 by omega,show z ≠ 16 by omega]
  obtain ⟨t,run,result,save⟩ := radixLoop_eval (s:=r-h) (i:=0) (j:=h)
    ((same 2 (by decide)).trans zero) ((same 3 (by decide)).trans one)
    (by simp [d,c,b,write]) (by simp [d,c,b,a,write]) (by simp [d,c,write]) (write_same ..)
    (Nat.zero_le _) (by omega) bits regs
  rw [Nat.sub_add_cancel valid,Nat.zero_add] at result
  rw [show 7*h+5 = 1+(1+(1+(1+(7*h+1)))) by omega]
  exact ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq run))),result,
    fun z hz => (save _ hz).trans (same _ hz)⟩

theorem radix_exact (zero : m 2 = 0) (one : m 3 = 1) (row : m 11 = r) (col : m 12 = h)
    (size : r ≤ n) (quota : h ≤ n) (bits : 2*n+5 ≤ W) (regs : Addr H W 80) :
    ∃ t, Eval H W radix m t (radixCost r h) ∧ t 13 = ways r h ∧
      (∀ z, z < 13 ∨ 16 < z → t z = m z) := by
  have reg (z : Nat) (hz : z ≤ 16) : Addr H W z := regs.down (by omega)
  let a := write m 14 ((h : Int)-r)
  have fit : Data W ((h : Int)-r) := by
    have bound : ((h : Int)-r).natAbs ≤ n := by omega
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.log2_le_self _) bound) 2) (by omega)
  have step := Eval.binary .sub (m:=m) (reg 14 (by decide)) (reg 12 (by decide))
    (reg 11 (by decide)) fit (by rw [Bin.apply,col,row])
  have diff : a 14 = (h : Int)-r := write_same ..
  unfold radixCost
  split
  · next invalid =>
    have reset : Eval H W (.op (.literal 13 0)) a (write a 13 0) 1 :=
      .op (.literal (reg 13 (by decide)) (reg 0 (by decide)).data)
    have ret : write a 13 0 2 ≤ 0 := by simp [a,write,zero]
    refine ⟨_,step.seq (.thenPos (reg 14 (by decide)) (by change 0 < a 14; omega) reset
      (reg 2 (by decide)) ret),?_,?_⟩
    · rw [(ways_zero r h).mpr invalid]
      simp
    · intro z hz
      simp [a,write,show z ≠ 13 by omega,show z ≠ 14 by omega]
  · next valid =>
    obtain ⟨t,run,result,save⟩ := feasible_eval (m:=a) (r:=r) (h:=h)
      (by simp [a,write,zero]) (by simp [a,write,one]) (by simp [a,write,row])
      (by simp [a,write,col]) (by omega) size bits regs
    rw [show 7*h+7 = 1+(1+(7*h+5)) by omega]
    refine ⟨_,step.seq (.elseNonpos (reg 14 (by decide)) (by change a 14 ≤ 0; omega) run),result,?_⟩
    intro z hz
    exact (save z hz).trans (write_other (by omega) _ _)

theorem radix_eval (zero : m 2 = 0) (one : m 3 = 1) (row : m 11 = r) (col : m 12 = h)
    (size : r ≤ n) (quota : h ≤ n) (bits : 2*n+5 ≤ W) (regs : Addr H W 80) :
    ∃ t l, l ≤ 12*r+10 ∧ Eval H W radix m t l ∧ t 13 = ways r h ∧
      (∀ z, z < 13 ∨ 16 < z → t z = m z) := by
  obtain ⟨t,run,result,save⟩ := radix_exact zero one row col size quota bits regs
  have cost := radixCost_le r h
  exact ⟨_,_,by omega,run,result,save⟩

end MSSC.RAM.Flow.QuotaK
