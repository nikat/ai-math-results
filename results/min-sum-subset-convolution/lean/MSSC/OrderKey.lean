import MSSC.HistAddress
import MSSC.OrderMath

/-! Flatten a structural index and a canonical residue into one
unsigned sort key. All products and sums are charged to the word bound. -/
namespace MSSC.RAM.Flow.OrderK

variable {i w k Q H W : Nat} {value : Int} {m : Mem}

def makeKey : Cmd :=
  .seq (.op (.div 15 11 46))
  (.seq (.op (.mul 15 46 15))
  (.seq (.op (.sub 15 11 15))
  (.seq (.op (.mul 16 10 46)) (.op (.add 15 16 15)))))

theorem code_lt (pos : 0 < Q) (value : Int) (idx : i < 2^w) (fits : Q ≤ 2^k) :
    i*Q+(Cyclic.key pos value).val < 2^(w+k) := by
  have le := Nat.mul_le_mul idx fits
  rw [Nat.succ_mul] at le
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Cyclic.key pos value).isLt _) le

theorem makeKey_eval (structureIn : m 10 = i) (keyIn : m 11 = value)
    (modulus : m 46 = Q) (pos : 0 < Q) (regs : Addr H W 46) (idx : i < 2^w)
    (bound : value.natAbs ≤ 2^w) (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    ∃ t, Eval H W makeKey m t 5 ∧ t 15 = ↑(i*Q+(Cyclic.key pos value).val : Nat) ∧
      (∀ j, j ≠ 15 → j ≠ 16 → t j = m j) := by
  obtain ⟨dq,dm⟩ := HistK.quotient_width pos bound fits bits
  let r := (Cyclic.key pos value).val
  have limit : i*Q+r < 2^(w+k) := code_lt pos value idx fits
  have small (x : Nat) (hx : x ≤ 2^(w+k)) : Data W (x : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=w+k) (by simpa using hx)) (by omega)
  have key := regs.down (j:=11) (by decide)
  have out := regs.down (j:=15) (by decide)
  have tmp := regs.down (j:=16) (by decide)
  let a := write m 15 (value / Q)
  let b := write a 15 ((Q : Int) * (value / Q))
  let c := write b 15 r
  let d := write c 16 (i*Q : Nat)
  have e₁ := Eval.binary .div (m:=m) out key regs dq (by rw [Bin.apply,keyIn,modulus])
  have e₂ := Eval.binary .mul (m:=a) out regs out dm (by simp [Bin.apply,a,write,modulus])
  have e₃ := Eval.binary .sub (m:=b) out key out (small r (by omega))
    (by simp [Bin.apply,b,a,write,keyIn,r,Cyclic.key_cast,Int.emod_def])
  have e₄ := Eval.binary .mul (m:=c) tmp (regs.down (j:=10) (by decide)) regs
    (small (i*Q) (by omega)) (by simp [Bin.apply,c,b,a,write,structureIn,modulus])
  have e₅ := Eval.binary .add (m:=d) out tmp out (small (i*Q+r) (Nat.le_of_lt limit))
    (by simp [Bin.apply,d,c,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),write_same ..,?_⟩
  intro j h₁ h₂
  simp [d,c,b,a,write,h₁,h₂]

end MSSC.RAM.Flow.OrderK
