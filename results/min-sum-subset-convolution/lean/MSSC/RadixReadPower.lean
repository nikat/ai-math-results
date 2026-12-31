import MSSC.RadixLayout
import MSSC.RadixFast

/-! Compute the scale for the first output digit. The record address
computed for the load is kept in register 28 for the two stores. -/
namespace MSSC.RAM.Flow.Radix
open Suffix Butterfly

variable {n k H W : Nat} {m : Mem} {h : Int}

private def readExponent : Cmd :=
  .seq (.op (.mul 28 25 26))
  (.seq (.op (.add 28 24 28))
  (.seq (.op (.load 29 28))
  (.seq (.op (.add 29 29 29))
  (.seq (.op (.mul 30 27 6))
  (.seq (.op (.add 31 30 29))
        (.op (.mul 33 5 31)))))))

private theorem readExponent_eval (s : Mask.Addr n) (base : Base n k m)
    (toPtr : m 24 = ↑(recordAddr n 0)) (num : m 26 = ↑(offset s))
    (wt : m 27 = ↑(weight s)) (pref : m (recordAddr n (offset s)) = h)
    (hn : 0 ≤ h) (cap : target k s h 0 < (n+1)*stride k)
    (ptr : Addr H W (recordAddr n (offset s))) (bits : payload n k + 2 ≤ W) :
    ∃ t, Eval H W readExponent m t 7 ∧
      t 28 = ↑(recordAddr n (offset s)) ∧ t 33 = ↑((2*n+1)*target k s h 0 : Nat) ∧
      (∀ j, j < 28 ∨ j = 32 ∨ 33 < j → t j = m j) := by
  have far : 64 ≤ recordAddr n (offset s) := by unfold recordAddr; omega
  have r₅ : Addr H W 5 := ptr.down (by omega)
  have r₆ : Addr H W 6 := ptr.down (by omega)
  have r₂₄ : Addr H W 24 := ptr.down (by omega)
  have r₂₅ : Addr H W 25 := ptr.down (by omega)
  have r₂₆ : Addr H W 26 := ptr.down (by omega)
  have r₂₇ : Addr H W 27 := ptr.down (by omega)
  have r₂₈ : Addr H W 28 := ptr.down (by omega)
  have r₂₉ : Addr H W 29 := ptr.down (by omega)
  have r₃₀ : Addr H W 30 := ptr.down (by omega)
  have r₃₁ : Addr H W 31 := ptr.down (by omega)
  have r₃₃ : Addr H W 33 := ptr.down (by omega)
  have off : Addr H W (3*offset s) := ptr.down (by unfold recordAddr; omega)
  have keyLen := Nat.le_trans (Nat.le_of_lt cap) (payload_ge n k)
  have maxExp := payload_exp n k (Nat.le_of_lt cap)
  have expFit : Data W ((2*n+1)*target k s h 0 : Nat) := nat_data (by omega)
  have keyFit : Data W (target k s h 0 : Int) := nat_data (by omega)
  rw [target] at keyLen
  have wtFit : Data W (weight s * stride k : Nat) := nat_data (by omega)
  have hFit : Data W h := by
    rw [←Int.toNat_of_nonneg hn]
    exact nat_data (by omega)
  have hd := Int.toNat_of_nonneg (show 0 ≤ 2*h by omega)
  have dFit : Data W (2*h) := by
    rw [←hd]
    exact nat_data (by omega)
  let s₁ := write m 28 (3*offset s : Nat)
  let s₂ := write s₁ 28 (recordAddr n (offset s))
  let s₃ := write s₂ 29 h
  let s₄ := write s₃ 29 (2*h)
  let s₅ := write s₄ 30 (weight s * stride k : Nat)
  let s₆ := write s₅ 31 (target k s h 0)
  have e₁ := Eval.binary .mul (m:=m) r₂₈ r₂₅ r₂₆ off.data
    (by simp [Bin.apply,base.three,num])
  have e₂ := Eval.binary .add (m:=s₁) r₂₈ r₂₄ r₂₈ ptr.data
    (by simp [Bin.apply,s₁,write,toPtr,recordAddr])
  have e₃ := Eval.load (m:=s₂) r₂₉ r₂₈ ptr hFit (write_same ..)
    (by simp [s₂,s₁,write,show recordAddr n (offset s) ≠ 28 by omega,pref])
  have e₄ := Eval.binary .add (m:=s₃) r₂₉ r₂₉ r₂₉ dFit
    (by simp [Bin.apply,s₃,Int.two_mul])
  have e₅ := Eval.binary .mul (m:=s₄) r₃₀ r₂₇ r₆ wtFit
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,wt,base.spacing])
  have e₆ := Eval.binary .add (m:=s₅) r₃₁ r₃₀ r₂₉ keyFit
    (by simp [Bin.apply,s₅,s₄,write,target,hd])
  have e₇ := Eval.binary .mul (m:=s₆) r₃₃ r₅ r₃₁ expFit
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,base.scale])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,write_same ..,?_⟩
  · simp [s₆,s₅,s₄,s₃,s₂,write]
  · intro j hj
    simp [s₆,s₅,s₄,s₃,s₂,s₁,write,show j ≠ 28 by omega,show j ≠ 29 by omega,
      show j ≠ 30 by omega,show j ≠ 31 by omega,show j ≠ 33 by omega]

def readPower : Cmd := .seq pop (.seq readExponent fastPower)

theorem readPower_eval (s : Mask.Addr n) (base : Base n k m)
    (toPtr : m 24 = ↑(recordAddr n 0)) (num : m 26 = ↑(offset s))
    (pref : m (recordAddr n (offset s)) = h) (hn : 0 ≤ h)
    (cap : target k s h 0 < (n+1)*stride k)
    (ptr : Addr H W (recordAddr n (offset s))) (high : 256*2^n ≤ H)
    (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t l, l ≤ 40*n+16*k+111 ∧ Eval H W readPower m t l ∧
      t 28 = ↑(recordAddr n (offset s)) ∧ t 34 = radix n ^ target k s h 0 ∧
      (∀ j, (j < 27 ∨ j = 32 ∨ 34 < j) → j ≠ 7 → t j = m j) := by
  have far : 64 ≤ recordAddr n (offset s) := by unfold recordAddr; omega
  have r₃₄ : Addr H W 34 := ptr.down (by omega)
  have maxExp := payload_exp n k (Nat.le_of_lt cap)
  obtain ⟨u,scan,wt,keep⟩ := pop_exact s base.sz base.z base.o base.two num high (W:=W) (by omega)
  have ub : Base n k u := base.frame (fun j hj => keep j (by omega))
  obtain ⟨v,calcExp,cursor,ex,save⟩ := readExponent_eval s ub
    ((keep 24 (by decide)).trans toPtr) ((keep 26 (by decide)).trans num) wt
    ((keep _ (by omega)).trans pref) hn cap ptr (by omega)
  obtain ⟨t,_,time,pow,out,rest⟩ := fastPower_eval ((save 2 (by decide)).trans ub.z)
    ((save 3 (by decide)).trans ub.o) ((save 4 (by decide)).trans ub.two) ex r₃₄ maxExp bits
  refine ⟨_,_,?_,scan.seq (calcExp.seq pow),?_,?_,?_⟩
  · omega
  · exact (rest 28 (by omega) (by decide)).trans cursor
  · rw [out,radix,←Int.pow_mul]
  · intro j hj ne
    rw [rest j (by omega) ne,save j (by omega),keep j (by omega)]

end MSSC.RAM.Flow.Radix
