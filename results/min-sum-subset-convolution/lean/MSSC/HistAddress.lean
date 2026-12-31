import MSSC.RingHistogram
import MSSC.FlowStep

/-! Signed keys use Euclidean division. Register 15 contains the
quotient, multiple, residue and then the destination address. -/
namespace MSSC.RAM.Flow.HistK

variable {H W i y P Q w k : Nat} {value : Int} {m : Mem}

def address : Cmd :=
  .seq (.op (.div 15 11 46))
  (.seq (.op (.mul 15 46 15))
  (.seq (.op (.sub 15 11 15))
  (.seq (.op (.mul 15 15 21))
  (.seq (.op (.add 15 20 15)) (.op (.add 15 15 10))))))

theorem quotient_width (pos : 0 < Q) (bound : value.natAbs ≤ 2^w)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    Data W (value / Q) ∧ Data W ((Q : Int) * (value / Q)) := by
  have le : ((Q : Int) * (value / Q)).natAbs ≤ 2^(w+k+1) := by
    have eq : (Q : Int) * (value / Q) = value - (Cyclic.key pos value).val := by
      rw [Cyclic.key_cast,Int.emod_def]
      omega
    rw [eq,Nat.pow_succ]
    refine Nat.le_trans (Int.natAbs_sub_le ..) ?_
    rw [Int.natAbs_natCast]
    have := (Cyclic.key pos value).isLt
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w+k by omega)
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ w+k by omega)
    omega
  have small : (value / Q).natAbs ≤ 2^(w+k+1) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast] at le
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos) le
  exact ⟨Nat.le_trans (Kron.width_of_pow small) (by omega),
    Nat.le_trans (Kron.width_of_pow le) (by omega)⟩

theorem address_eval (index : m 10 = i) (keyIn : m 11 = value)
    (base : m 20 = y) (stride : m 21 = P) (modulus : m 46 = Q) (pos : 0 < Q)
    (hi : i < P) (lo : 80 ≤ y) (last : Addr H W (y+Q*P))
    (bound : value.natAbs ≤ 2^w) (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    ∃ t, Eval H W address m t 6 ∧ t 15 = ↑(y+(Cyclic.key pos value).val*P+i : Nat) ∧
      (∀ j, j < 10 ∨ j = 12 ∨ 19 < j → t j = m j) := by
  obtain ⟨dq,dm⟩ := quotient_width pos bound fits bits
  let r := (Cyclic.key pos value).val
  have valid : r*P+i < Q*P := by
    have le := Nat.mul_le_mul_right P (show r+1 ≤ Q from (Cyclic.key pos value).isLt)
    rw [Nat.succ_mul] at le
    omega
  have qr := Nat.le_mul_of_pos_right Q (show 0 < P by omega)
  have lt : r < Q := (Cyclic.key pos value).isLt
  have reg (j : Nat) (hj : j ≤ 46) : Addr H W j := last.down (by omega)
  have ptr := reg 15 (by decide)
  let a := write m 15 (value / Q)
  let b := write a 15 ((Q : Int) * (value / Q))
  let c := write b 15 r
  let d := write c 15 (r*P : Nat)
  let e := write d 15 (y+r*P : Nat)
  have e₁ := Eval.binary .div (m:=m) ptr (reg 11 (by decide)) (reg 46 (by decide)) dq
    (by rw [Bin.apply,keyIn,modulus])
  have e₂ := Eval.binary .mul (m:=a) ptr (reg 46 (by decide)) ptr dm
    (by simp [Bin.apply,a,write,modulus])
  have e₃ := Eval.binary .sub (m:=b) ptr (reg 11 (by decide)) ptr
    (last.down (j:=r) (by omega)).data
    (by simp [Bin.apply,b,a,write,keyIn,r,Cyclic.key_cast,Int.emod_def])
  have e₄ := Eval.binary .mul (m:=c) ptr ptr (reg 21 (by decide))
    (last.down (j:=r*P) (by omega)).data
    (by simp [Bin.apply,c,b,a,write,stride])
  have e₅ := Eval.binary .add (m:=d) ptr (reg 20 (by decide)) ptr
    (last.down (j:=y+r*P) (by omega)).data
    (by simp [Bin.apply,d,c,b,a,write,base])
  have e₆ := Eval.binary .add (m:=e) ptr ptr (reg 10 (by decide))
    (last.down (j:=y+r*P+i) (by omega)).data
    (by simp [Bin.apply,e,d,c,b,a,write,index])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),write_same ..,?_⟩
  intro j hj
  simp [e,d,c,b,a,write,show j ≠ 15 by omega]

end MSSC.RAM.Flow.HistK
