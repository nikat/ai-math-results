import MSSC.MomentMemory

/-! Arithmetic on a single label. Registers 11 to 14 hold the dense
count, left sum, right sum and target. Registers 15 to 17 hold the
moving moment, moving count and kernel. The comparison tests either
sign of the corrected first moment. -/
namespace MSSC.RAM.Flow.MomentK

variable {H W K N : Nat} {m : Mem} {U X Y Z A C S : Int}

def compare : Cmd :=
  .branch 19 2 (.op (.literal 21 1))
    (.seq (.op (.sub 21 2 19))
      (.branch 21 2 (.op (.literal 21 1)) (.op (.literal 21 0))))

theorem compare_eval (zero : m 2 = 0) (value : m 19 = S) (fit : Data W S)
    (regs : Addr H W 79) :
    ∃ t l, l ≤ 5 ∧ Eval H W compare m t l ∧ t 21 = (if S = 0 then 0 else 1) ∧
      (∀ j, j ≠ 21 → t j = m j) := by
  have z := regs.down (j:=2) (by decide)
  have s := regs.down (j:=19) (by decide)
  have flag := regs.down (j:=21) (by decide)
  have yes (u : Mem) : Eval H W (.op (.literal 21 1)) u (write u 21 1) 1 :=
    .op (.literal flag (regs.down (j:=1) (by decide)).data)
  by_cases pos : 0 < S
  · exact ⟨_,_,by decide,.thenPos s (by omega) (yes m) z (by simp [write,zero]),
      by simp [write,show S ≠ 0 by omega],fun _ ne => write_other ne _ _⟩
  let u := write m 21 (-S)
  have neg : Data W (-S) := by simpa [Data] using fit
  have ev := Eval.binary .sub (m:=m) flag z s neg (by simp [Bin.apply,zero,value])
  have save (j : Nat) (ne : j ≠ 21) : u j = m j := write_other ne _ _
  by_cases e : S = 0
  · have no : Eval H W (.op (.literal 21 0)) u (write u 21 0) 1 :=
      .op (.literal flag (regs.down (j:=0) (by decide)).data)
    exact ⟨_,_,by decide,.elseNonpos s (by omega)
      (ev.seq (.elseNonpos flag (by simp [write,e]) no)),
      by simp [write,e],fun j ne => (write_other ne _ _).trans (save j ne)⟩
  · exact ⟨_,_,by decide,.elseNonpos s (by omega)
      (ev.seq (.thenPos flag (by simp [write]; omega) (yes u) z (by simp [u,write,zero]))),
      by simp [write,e],fun j ne => (write_other ne _ _).trans (save j ne)⟩

def check : Cmd :=
  .seq (.op (.mul 18 14 11))
  (.seq (.op (.add 19 12 13))
  (.seq (.op (.sub 19 19 18))
  (.seq (.op (.sub 19 19 15))
  (.seq (.op (.sub 20 11 16))
  (.seq (.op (.div 20 20 17)) compare)))))

structure Limits (W : Nat) (U X Y Z A C : Int) (N : Nat) : Prop where
  product : Data W (Z*U)
  sum : Data W (X+Y)
  moment : Data W (X+Y-Z*U)
  net : Data W (X+Y-Z*U-A)
  scaled : Data W (U-C)
  count : Data W (N : Int)

theorem check_eval (zero : m 2 = 0) (unit : m 11 = U) (left : m 12 = X) (right : m 13 = Y)
    (target : m 14 = Z) (moved : m 15 = A) (copies : m 16 = C) (kernel : m 17 = K)
    (pos : 0 < K) (eq : U-C = (K : Int)*N)
    (fit : Limits W U X Y Z A C N) (regs : Addr H W 79) :
    ∃ t l, l ≤ 11 ∧ Eval H W check m t l ∧ t 19 = X+Y-Z*U-A ∧ t 20 = N ∧
      t 21 = (if X+Y-Z*U = A then 0 else 1) ∧
      (∀ j, j < 18 ∨ 21 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) := regs.down (j:=j) hj
  have r₁₈ := reg 18 (by decide)
  have r₁₉ := reg 19 (by decide)
  have r₂₀ := reg 20 (by decide)
  let s₁ := write m 18 (Z*U)
  let s₂ := write s₁ 19 (X+Y)
  let s₃ := write s₂ 19 (X+Y-Z*U)
  let s₄ := write s₃ 19 (X+Y-Z*U-A)
  let s₅ := write s₄ 20 (U-C)
  let s₆ := write s₅ 20 N
  have e₁ := Eval.binary .mul (m:=m) r₁₈ (reg 14 (by decide)) (reg 11 (by decide))
    fit.product (by simp [Bin.apply,target,unit])
  have e₂ := Eval.binary .add (m:=s₁) r₁₉ (reg 12 (by decide)) (reg 13 (by decide))
    fit.sum (by simp [Bin.apply,s₁,write,left,right])
  have e₃ := Eval.binary .sub (m:=s₂) r₁₉ r₁₉ r₁₈ fit.moment (by simp [Bin.apply,s₂,s₁,write])
  have e₄ := Eval.binary .sub (m:=s₃) r₁₉ r₁₉ (reg 15 (by decide)) fit.net
    (by simp [Bin.apply,s₃,s₂,s₁,write,moved])
  have e₅ := Eval.binary .sub (m:=s₄) r₂₀ (reg 11 (by decide)) (reg 16 (by decide)) fit.scaled
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,unit,copies])
  have e₆ := Eval.binary .div (m:=s₅) r₂₀ r₂₀ (reg 17 (by decide)) fit.count
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,kernel,eq,←Int.natCast_mul,←Int.natCast_ediv,
      Nat.mul_div_cancel_left N pos])
  have same (j : Nat) (hj : j < 18 ∨ 21 < j) : s₆ j = m j := by
    simp [s₆,s₅,s₄,s₃,s₂,s₁,write,show j ≠ 18 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega]
  have mark : s₆ 19 = X+Y-Z*U-A := by simp [s₆,s₅,s₄,write]
  obtain ⟨t,l,time,ev,out,keep⟩ := compare_eval ((same 2 (by decide)).trans zero) mark fit.net regs
  refine ⟨t,_,?_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq ev))))),
    (keep 19 (by decide)).trans mark,(keep 20 (by decide)).trans (write_same ..),?_,
    fun j hj => (keep j (by omega)).trans (same j hj)⟩
  · omega
  · simp only [out,Int.sub_eq_zero]

end MSSC.RAM.Flow.MomentK
