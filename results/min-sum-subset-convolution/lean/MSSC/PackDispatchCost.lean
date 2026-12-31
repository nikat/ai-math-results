import MSSC.PackDispatchCostSpace

/-! One clock and one temporary memory allowance per input size.
All orders and all filter rounds use the same fixed bank. -/
namespace MSSC.Edition2.Profile
noncomputable section
variable {D : Design} {c digit k : ℕ}

namespace Fixed
variable (F : Fixed D c digit)

def dispatchTime (k n : ℕ) :=
  budget D.timeRate (F.degree+F.base.height k+11) n * 2^(n/k+dispatchExtra n digit)

def dispatchSpace (n : ℕ) :=
  budget D.spaceRate (F.degree+dispatchDegree digit (2^F.base.phi) F.K) n * 2^dispatchExtra n digit

theorem dispatch_time (hc : 2 ≤ c) (pos : 0 < k) {s : Sample D}
    (same : s.N = F.base.N) (large : s.height k ^ 2 ≤ s.n) :
    (s.menu large).count * s.dispatchPrice digit ≤ F.dispatchTime k s.n := by
  have h := s.dispatch_time hc (F.sized s same) pos large digit
  have ht : s.height k = F.base.height k := by rw [Sample.height,Sample.kind,same];rfl
  rwa [ht] at h

theorem dispatch_space (hc : 2 ≤ c) {s : Sample D} (same : s.N = F.base.N)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    {j base dest : ℕ} (step : j ≤ Rounds.jMax s.n s.K)
    (room : base + F.dispatchSpace s.n ≤ dest) :
    (s.dispatch slots ok (Rounds.tau s.n s.K s.t j)).Space
      (Rounds.e s.n j) j digit (2^F.base.phi) F.K base dest := by
  have h : s.phi = F.base.phi := by rw [Sample.phi,same];rfl
  rw [← h]
  apply s.dispatch_space hc (F.sized s same) slots ok step
  rw [h]
  exact room

end Fixed

/-- The order count times the price of any single dispatch obeys
the same bound, with a common temporary memory size for the entire
menu. The fixed plan is obtained from the finite certificate. -/
theorem dispatch_bounds (valid : D ∈ designs) (hc : 2 ≤ c) (hd : 0 < digit) (pos : 0 < k) :
    ∃ F : Fixed D c digit, ∀ s : Sample D, s.N = F.base.N →
      ∀ large : s.height k ^ 2 ≤ s.n,
      ∀ (slots : List ℕ) (ok : (List.range s.n).Perm slots) (j : ℕ), j ≤ Rounds.jMax s.n s.K →
      let z := s.dispatch slots ok (Rounds.tau s.n s.K s.t j)
      (s.menu large).count * z.price (Rounds.e s.n j) j digit (2^F.base.phi) ≤
        F.dispatchTime k s.n ∧
      ∀ base : ℕ, z.Space (Rounds.e s.n j) j digit (2^F.base.phi) F.K base
        (base + F.dispatchSpace s.n) := by
  obtain ⟨F⟩ := fixed valid hc hd
  refine ⟨F,?_⟩
  intro s same large slots ok j step z
  refine ⟨?_,fun _ => F.dispatch_space hc same slots ok step le_rfl⟩
  have eq : s.phi = F.base.phi := by rw [Sample.phi,same];rfl
  rw [← eq]
  exact (Nat.mul_le_mul_left _ (s.dispatch_price slots ok step digit)).trans
    (F.dispatch_time hc pos same large)

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.dispatch_bounds
