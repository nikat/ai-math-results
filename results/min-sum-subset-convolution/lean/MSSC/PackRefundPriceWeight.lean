import MSSC.PackRefundPrice
import MSSC.PackProfileDispatch

/-! Compare the exact correction indices with the record counts
charged by the selected binary matrix. A nonzero global address
may still have zero fields in some or all of its letter copies. -/
namespace MSSC.Edition2
open Mask MSSC.Edition2.Binary RAM.Flow.Butterfly

private theorem repeated_records {r : ℕ} (u : Cost r) (f : Addr r → ℕ)
    (bound : ∀ a, (f a : ℤ) ≤ u.records a) (x b : ℕ) :
    ((List.ofFn (fun i : Fin b => f (Little.addr r x i))).prod : ℤ) ≤
      (u.repeated b).records (unravel (r*b) (x % 2^(r*b))) := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [List.ofFn_succ_last,List.prod_append,List.prod_singleton,Int.natCast_mul]
    let a := unravel (r*b+r) (x%2^(r*b+r))
    change _ ≤ (u.repeated b).records (Binary.low (r*b) r a) * u.records (Binary.high (r*b) r a)
    have e : offset a = x%2^(r*b+r) := offset_unravel (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [Binary.low,Binary.high,e,Nat.pow_add,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
    exact Int.mul_le_mul ih (bound _) (Int.natCast_nonneg _) ((u.repeated b).nonneg _)

private theorem tail_nonzero (f : ℕ → ℕ) (t : ℕ) :
    (nsum (fun i => f (i+1)) (2^t-1) : ℤ) = nonzero (fun a : Addr t => ↑(f (offset a))) := by
  have h (n : ℕ) : nsum f (n+1) = f 0 + nsum (fun i => f (i+1)) n := by
    induction n with
    | zero => simp [nsum]
    | succ n ih =>
      change nsum f (n+1) + f (n+1) = f 0 + (nsum (fun i => f (i+1)) n + f (n+1))
      rw [ih,Nat.add_assoc]
  have e := h (2^t-1)
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _)] at e
  rw [← Masks.nonzero_cast,e,Int.natCast_add]
  omega

namespace Dense.Pattern
open Block

variable {m d r : ℕ} {p : Sheet m d r} (v : Pattern p)

theorem weight_records (w : Zone) (sum : Zone → ℕ → ℕ)
    (u : Cost v.z.n) (l : Cost p.L.t)
    (outer : ∀ x, x < 2^v.z.n → (sum v.z x : ℤ) ≤ u.records (unravel v.z.n x))
    (inner : ∀ a, (sum w (p.shift a) : ℤ) ≤ l.records a) :
    (v.weight w sum : ℤ) ≤ nonzero (fun a : Addr v.t =>
      (u.pair (l.repeated v.b)).records (image v.e a)) := by
  rw [weight,tail_nonzero]
  apply nonzero_mono
  intro a
  simp only [weightAt,Int.natCast_mul,Cost.pair,Masks.low_mask]
  have h := repeated_records l (fun z => sum w (p.shift z)) inner (v.localCode (offset a)) v.b
  rw [Nat.mod_eq_of_lt (v.local_lt _)] at h
  rw [Binary.high,image,offset_unravel (act_lt ..)]
  exact Int.mul_le_mul (outer _ (v.delta_lt _)) h (Int.natCast_nonneg _) (u.nonneg _)

end Dense.Pattern
end MSSC.Edition2
