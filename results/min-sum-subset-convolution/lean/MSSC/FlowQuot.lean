import MSSC.FlowCurrent

/-! Dividing the shifted input by a power of two exposes the current
prefix and its next bit in a single integer. -/
namespace MSSC.RAM.Flow.Scale
open Refine

private theorem drop_bit {n : Nat} (β k : Nat) (f : Table n) (i : Index n) :
    pref β (k+1) f i / 2 = pref β k f i := by
  have h := bit_bound β k f i
  unfold IsDigit at h
  rw [pref_next]
  omega

theorem drop_bits {n : Nat} (β k d : Nat) (f : Table n) (i : Index n) :
    pref β (k+d) f i / 2^d = pref β k f i := by
  induction d with
  | zero => rw [Nat.add_zero,Int.pow_zero,Int.ediv_one]
  | succ d ih =>
    rw [Nat.add_succ,Int.pow_succ,Int.mul_comm _ 2,
      ← Int.ediv_ediv_of_nonneg (by decide : 0 ≤ (2:Int)),drop_bit,ih]

theorem quot_eq {n β k : Nat} {f : Table n} (hf : Bounded β f) (hk : k ≤ β)
    (i : Index n) :
    (f i + 2^β) / 2^(β-k) = 2 * Refine.pref β k f i + Refine.bit β k f i := by
  have full : pref β (β+1) f i = f i + 2^β :=
    decodeSigned β f i ⟨Int.le_of_lt (hf i).1,(hf i).2⟩
  have cut := drop_bits β (k+1) (β-k) f i
  rw [show k+1+(β-k) = β+1 by omega,full,pref_next] at cut
  exact cut

theorem quot_data {β k W : Nat} {x : Int} (hx : -(2^β) < x ∧ x < 2^β)
    (_hk : k ≤ β) (width : β+4 ≤ W) :
    Data W x ∧ Data W (x+2^β) ∧ Data W ((x+2^β)/2^(β-k)) := by
  have pos : 0 ≤ x+2^β := by omega
  have low := Int.ediv_nonneg pos
    (Int.le_of_lt (Int.pow_pos (m:=β-k) (by decide : 0 < (2:Int))))
  have high := Int.ediv_le_self (2^(β-k)) pos
  have fit (v : Int) (h : v.natAbs ≤ 2^β*2) : Data W v := by
    rw [← Nat.pow_succ] at h
    exact Nat.le_trans (Kron.width_of_pow h) (by omega)
  have cast : (2 : Int)^β = ↑((2 : Nat)^β) := by rw [Int.natCast_pow]; rfl
  rw [cast] at hx low high ⊢
  exact ⟨fit _ (by omega),fit _ (by omega),fit _ (by omega)⟩

end MSSC.RAM.Flow.Scale
