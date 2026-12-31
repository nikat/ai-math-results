import MSSC.PackRefundPriceLists
import MSSC.PackRefundPricePairs
import MSSC.PackDispatchCost

/-! A single integer bound on every correction in the profile.
Only the mathematical price uses a maximum over the rounds. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
variable {D : Design} (s : Sample D) {c d j : ℕ}

def refundStep (j : ℕ) :=
  let u := Rounds.tau s.n s.K s.t j
  let v := s.pattern (List.range s.n) (List.Perm.refl _) u
  4^(j+1)*(v.keys + v.leftPrice s.localZone + v.rightPrice s.localZone + 1) +
    v.pairPrice s.localZone / 2^Rounds.d s.n j

def refundPrice := (Finset.range (Rounds.jMax s.n s.K + 1)).sup s.refundStep

theorem refund_price (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    (step : j ≤ Rounds.jMax s.n s.K) :
    let v := s.pattern slots ok (Rounds.tau s.n s.K s.t j)
    4^(j+1)*(v.keys + v.leftPrice s.localZone + v.rightPrice s.localZone + 1) +
      v.pairPrice s.localZone / 2^Rounds.d s.n j ≤ s.refundPrice :=
  Finset.le_sup (f:=s.refundStep) (Finset.mem_range.mpr (Nat.lt_succ_of_le step))

theorem refund_offsets (step : j ≤ Rounds.jMax s.n s.K) :
    18 * 4^(j+1) ≤ 2^(12*Rounds.h s.n) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show 18 ≤ 2^5 by decide))
  change 2^5 * (2^2)^(j+1) ≤ _
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Rounds.rounds_le s.K_log2_le
  have := Rounds.h_pos s.n
  omega

private theorem combine {x y z p q : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hq : 1 ≤ q)
    (hx : a*x ≤ b) (hy : a*y ≤ 4*b) (hz : a*z ≤ 4*b) (ha : a ≤ b) (hp : a*p ≤ 8*b) :
    a * (↑(q*(x+y+z+1)+p:ℕ):ℝ) ≤ ↑(18*q:ℕ)*b := by
  have r : (1:ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ = q*(a*x+a*y+a*z+a)+a*p := by push_cast;ring
    _ ≤ q*(b+4*b+4*b+b)+8*b :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hx hy) hz) ha) (Nat.cast_nonneg _)) hp
    _ ≤ _ := by
      push_cast
      linarith only [le_mul_of_one_le_left hb r]

theorem order_budget (sized : s.Sized c d) : s.A ≤ budget D.timeRate d s.n := by
  have u : s.A ≤ s.taskCount := le_mul_of_one_le_right s.A_pos.le (one_le_pow₀ s.Q_one)
  have v : s.taskCount ≤ s.work7 :=
    le_mul_of_one_le_right (s.A_pos.le.trans u) (one_le_pow₀ (by norm_num))
  exact u.trans (v.trans sized.2.2.2.2.2.2.1.le)

theorem refund_step (hc : 2 ≤ c) (localC : s.localChecks c) (sized : s.Sized c d)
    (step : j ≤ Rounds.jMax s.n s.K) :
    s.A * s.refundStep j ≤ 2^(12*Rounds.h s.n) * budget D.timeRate d s.n := by
  let id := List.range s.n
  let ok := List.Perm.refl id
  have hu := Rounds.tau_le s.n s.K s.t j
  have x := (s.refund_all_keys id ok hc hu).trans sized.2.2.2.2.1
  have y := (s.refund_left id ok hc localC hu).trans
    (mul_le_mul_of_nonneg_left sized.2.2.1 (by norm_num))
  have z := (s.refund_right id ok hc hu).trans
    (mul_le_mul_of_nonneg_left sized.2.2.2.2.1 (by norm_num))
  have p := (s.refund_pairs hc localC id ok j).trans
    (mul_le_mul_of_nonneg_left sized.2.1 (by norm_num))
  have h := combine (Nat.cast_nonneg _) (Nat.one_le_pow (j+1) 4 (by decide))
    x y z (s.order_budget sized) p
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast s.refund_offsets step)
    (Nat.cast_nonneg _))

theorem refund_bound (hc : 2 ≤ c) (localC : s.localChecks c) (sized : s.Sized c d) :
    s.A * s.refundPrice ≤ 2^(12*Rounds.h s.n) * budget D.timeRate d s.n := by
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_sup (Finset.range (Rounds.jMax s.n s.K + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) s.refundStep
  rw [refundPrice,e]
  exact s.refund_step hc localC sized (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

end
end MSSC.Edition2.Profile.Sample
