import MSSC.PackDispatchCostStreams
import MSSC.PackDispatchCostWidths

/-! A common natural-number bound for the price of a complete
dispatch, independent of the permutation and the filter round. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
variable {D : Design} (s : Sample D) {j : ℕ}

def tensorLoad := s.B * 2^(s.b*s.phi+s.d) * s.K * 2^s.loose
def streamLoad := s.B * 2^(s.a+s.n-s.m)
def cellLoad := s.C * s.cuts.length^s.b

def dispatchPrice (digit : ℕ) :=
  ((1+s.rowLoss)*s.tensorLoad + 5*s.rowLoss*s.streamLoad + s.cellLoad) *
    2^dispatchExtra s.n digit

theorem batch_cost (step : j ≤ Rounds.jMax s.n s.K) (digit : ℕ) :
    s.batchCount (Rounds.tau s.n s.K s.t j) * s.stepTensor j digit ≤
      (1+s.rowLoss)*s.tensorLoad * 2^dispatchExtra s.n digit := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (s.batch_budget (Rounds.tau_le ..)))
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (s.tensor_joint step digit)).trans
    (Nat.le_of_eq (by simp only [tensorLoad,Nat.mul_assoc]))

theorem stream_cost {u : ℕ} (hu : u ≤ s.t) :
    s.rowCountAt u * (5*(2^u*2^(s.n-s.m))) ≤ 5*s.rowLoss*s.streamLoad := by
  rw [streamLoad,show s.a+s.n-s.m = s.a+(s.n-s.m) by have := s.m_le;omega,Nat.pow_add]
  calc
    _ = 5 * (s.rowCountAt u * 2^u * 2^(s.n-s.m)) := by ac_rfl
    _ ≤ 5 * (s.rowLoss*s.B*2^s.a * 2^(s.n-s.m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.visit_budget hu))
    _ = _ := by ac_rfl

theorem dispatch_price (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    (step : j ≤ Rounds.jMax s.n s.K) (digit : ℕ) :
    (s.dispatch slots ok (Rounds.tau s.n s.K s.t j)).price (Rounds.e s.n j) j digit
      (2^s.phi) ≤ s.dispatchPrice digit := by
  let u := Rounds.tau s.n s.K s.t j
  apply Nat.le_trans ((s.dispatch slots ok u).price_bound ..)
  rw [dispatchPrice,Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add (s.batch_cost step digit) ?_)
    (Nat.mul_le_mul (s.dispatch_cells slots ok u) (s.dispatch_offsets step digit))
  change s.rowCountAt u * (5*(2^u*2^((s.pattern slots ok u).n-s.m))) ≤ _
  rw [s.pattern_length]
  exact (s.stream_cost (Rounds.tau_le ..)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end
end MSSC.Edition2.Profile.Sample
