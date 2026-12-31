import MSSC.ScoreRun
import MSSC.ExactPrefix

/-! Uniform word widths for one score trial. The multiplier bounds
cover every tested candidate, including a rejected final multiplier. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {D A M u Q H W d a b e q j : Nat} {g P : Pool} {ps : List Pool}

private theorem fits_pow {x k : Nat} (le : x ≤ 2^k) (bits : k+2 ≤ W) :
    Data W (x : Int) :=
  Nat.le_trans (Kron.width_of_pow (m:=k) (by simpa using le)) bits

theorem Safe.of_bounds (den : D ≤ 2^a) (allow : A ≤ 2^e) (scale : M*u ≤ 2^e)
    (modulus : Q ≤ 2^q) (size : (g::P::ps).length ≤ 2^j)
    (fit : ∀ V ∈ g::P::ps, V.events.length ≤ V.cap)
    (caps : ∀ V ∈ g::P::ps, V.cap ≤ 2^b)
    (bits : a+b+e+q+j+5 ≤ W) (low : 100 ≤ d) (far : Addr H W d) :
    Safe D A M u Q H W d g P ps := by
  have mem : P ∈ g::P::ps := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨dm,dn,da⟩ := capFits (Q:=Q) (W:=W) scale allow (fit P mem) (caps P mem) (by omega)
  exact ⟨far,low,fits_pow den (by omega),fits_pow allow (by omega),
    fits_pow (caps g List.mem_cons_self) (by omega),fits_pow modulus (by omega),
    scoreFits _ den size fit (by omega),dm,dn,da⟩

variable {n β J K B i p : Nat}

def trialBits (n β J : Nat) := (24*J+1)*(n+β+2)+n

theorem prefix_limit_le (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (hi : i ≤ J) :
    (limit (B*2^bitWidth J K))^i ≤ 2^trialBits n β J := by
  have log : K.log2 ≤ n := by
    by_cases zero : K = 0
    · simp [zero]
    · have pos := Nat.two_pow_pos n
      exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (by rw [Nat.pow_succ]; omega))
  apply Nat.le_trans (partial_size hk hb hi)
  rw [trialBits,Nat.pow_add 2 _ n,Nat.mul_comm (24*J+1),Nat.pow_mul 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n+β+2))) _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (Nat.min_le_left ..) log))

theorem trial_limit_le (hk : K ≤ 2^n) (hb : B ≤ n+β+10) :
    (limit (B*2^bitWidth J K))^J ≤ 2^trialBits n β J :=
  prefix_limit_le hk hb (Nat.le_refl _)

theorem prefix_scale_le (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (pos : 0 < B) (hi : i ≤ J) :
    (2^bitWidth J K)^i ≤ 2^trialBits n β J := by
  apply Nat.le_trans _ (prefix_limit_le hk hb hi)
  apply Nat.pow_le_pow_left
  unfold limit
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem trial_scale_le (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (pos : 0 < B) :
    (2^bitWidth J K)^J ≤ 2^trialBits n β J :=
  prefix_scale_le hk hb pos (Nat.le_refl _)

theorem trial_product_le (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (hi : i < J)
    (prev : Q ≤ (limit (B*2^bitWidth J K))^i) (candidate : p ≤ limit (B*2^bitWidth J K)) :
    Q*p ≤ 2^trialBits n β J := by
  apply Nat.le_trans (Nat.mul_le_mul prev candidate)
  rw [←Nat.pow_succ]
  exact prefix_limit_le hk hb hi

end MSSC.RAM.Flow.ScoreK
