import MSSC.FlowPair
import MSSC.KronWidth

/-! Decode both magnitudes after the root computation. The three
instructions leave the original payload and its square root intact. -/
namespace MSSC.RAM.Flow.Pack

def payload (x y : Int) : Nat := (pair x y).toNat / 4

theorem payload_small {x y : Int} {w : Nat} (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    payload x y < 2^(2*w+5) := by
  have h := pair_bound hx hy
  have pos := Nat.two_pow_pos (2*w+5)
  unfold payload
  omega

theorem payload_eq (x y : Int) :
    payload x y = (x.natAbs+y.natAbs)*(x.natAbs+y.natAbs)+y.natAbs := by
  simp only [payload,pair,Int.toNat_natCast]
  split <;> split <;> omega

theorem payload_sqrt (x y : Int) : (payload x y).sqrt = x.natAbs+y.natAbs := by
  have offset : payload x y - (payload x y).sqrt * (payload x y).sqrt = y.natAbs := by
    have h := congrArg Int.natAbs (right_pair x y)
    simp only [right,unpair] at h
    split at h <;> simpa only [payload,Int.natAbs_neg,Int.natAbs_natCast] using h
  have le := Nat.sqrt_le (payload x y)
  have eq := payload_eq x y
  apply Nat.mul_self_inj.mp
  omega

def magnitudes : Cmd :=
  .seq (.op (.mul 15 11 11))
    (.seq (.op (.sub 15 9 15)) (.op (.sub 13 11 15)))

theorem magnitudes_eval {H W w : Nat} {x y : Int} {m : Mem}
    (arg : m 9 = payload x y) (root : m 11 = (payload x y).sqrt)
    (reg : Addr H W 23) (bits : 2*w+7 ≤ W)
    (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    ∃ t, Eval H W magnitudes m t 3 ∧ t 13 = x.natAbs ∧ t 15 = y.natAbs ∧
      (∀ i, i ≠ 13 → i ≠ 15 → t i = m i) := by
  have a₉ : Addr H W 9 := reg.down (by decide)
  have a₁₁ : Addr H W 11 := reg.down (by decide)
  have a₁₃ : Addr H W 13 := reg.down (by decide)
  have a₁₅ : Addr H W 15 := reg.down (by decide)
  have fits (v : Nat) (hv : v ≤ 2^(2*w+5)) : Data W (v : Int) := by
    apply Nat.le_trans (Kron.width_of_pow (m:=2*w+5) _) bits
    rwa [Int.natAbs_natCast]
  let square := (x.natAbs + y.natAbs)*(x.natAbs + y.natAbs)
  have small : square ≤ 2^(2*w+5) := by
    apply Nat.le_trans _ (Nat.le_of_lt (payload_small hx hy))
    rw [payload_eq]
    exact Nat.le_add_right _ _
  have up : 2^w ≤ 2^(2*w+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ := Eval.binary .mul (m:=m) a₁₅ a₁₁ a₁₁ (fits square small) (by
    rw [Bin.apply,root,payload_sqrt]
    exact (Int.natCast_mul ..).symm)
  let m₁ := write m 15 square
  have h₂ := Eval.binary .sub (m:=m₁) a₁₅ a₉ a₁₅ (fits _ (Nat.le_trans hy up)) (by
    simp [m₁,write,Bin.apply,arg,payload_eq,square]
    omega)
  let m₂ := write m₁ 15 y.natAbs
  have h₃ := Eval.binary .sub (m:=m₂) a₁₃ a₁₁ a₁₅ (fits _ (Nat.le_trans hx up)) (by
    simp [m₂,m₁,write,Bin.apply,root,payload_sqrt])
  refine ⟨_,h₁.seq (h₂.seq h₃),by simp,by simp [m₂,write],?_⟩
  intro i h₁₃ h₁₅
  simp [m₂,m₁,write,h₁₃,h₁₅]

end MSSC.RAM.Flow.Pack
