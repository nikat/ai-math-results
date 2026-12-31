import MSSC.PackDispatchCostAllowance

/-! Convert polynomially many dispatches with fixed square-root
overheads to a single pair of bounds for the refinement pass. -/
namespace MSSC.Edition2.Profile
noncomputable section

private theorem padded {a n m d L w j e : ℕ} (P : ℕ)
    (floor : 2^n ≤ budget a d n * 2^w) (size : n ≤ m) (degree : d ≤ L)
    (loss : n/(2*rateUnit)+w+j ≤ e) :
    (m+2)^P * (budget a d n * 2^w + 2^n + 1) * 2^j ≤
      (m+2)^(P+2+L) * 2^(a*n/rateUnit+e) := by
  have pad : budget a d n * 2^w + 2^n + 1 ≤ (m+2)^2 * (budget a d n * 2^w) := by
    have three : 3 ≤ (m+2)^2 := (show 3 ≤ 2^2 by decide).trans
      (Nat.pow_le_pow_left (Nat.le_add_left ..) _)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ three)
    have := Nat.two_pow_pos n
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pad))
  have bit : exponent a n + w + j ≤ a*n/rateUnit + e := by
    rw [exponent,Nat.add_assoc (a*n/rateUnit),Nat.add_assoc (a*n/rateUnit)]
    exact Nat.add_le_add_left loss _
  have pow := (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) d).trans
    (Nat.pow_le_pow_right (by omega) degree)
  calc
    _ = (m+2)^(P+2) * (n+2)^d * 2^(exponent a n+w+j) := by
      simp only [budget,Nat.pow_add,Nat.mul_assoc]
    _ ≤ (m+2)^(P+2) * (m+2)^L * 2^(a*n/rateUnit+e) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ pow) (Nat.pow_le_pow_right (by decide) bit)
    _ = _ := by rw [← Nat.pow_add]

namespace Fixed
variable {D : Design} {c digit k : ℕ} (F : Fixed D c digit)

def passDegree (k P : ℕ) := P+2+max (F.degree+F.base.height k+11)
  (F.degree+dispatchDegree digit (2^F.base.phi) F.K)

theorem dispatch_bounds (k A B P : ℕ) {n m : ℕ} (size : n ≤ m) :
    (m+2)^P * (F.dispatchTime k n + 2^n + 1) * 2^(A*Rounds.h n) ≤
      (m+2)^(F.passDegree k P) * 2^(D.timeRate*n/rateUnit + dispatchLoss k digit A B n) ∧
    (m+2)^P * (F.dispatchSpace n + 2^n + 1) * 2^(B*Rounds.h n) ≤
      (m+2)^(F.passDegree k P) * 2^(D.spaceRate*n/rateUnit + dispatchLoss k digit A B n) := by
  have order := Nat.zero_le (n/k)
  refine ⟨padded P (F.dispatchTime_floor k n) size (le_max_left ..) ?_,
    padded P (F.dispatchSpace_floor n) size (le_max_right ..) ?_⟩ <;>
    rw [dispatchLoss,dispatchExtra,Nat.add_mul,Nat.add_mul] <;> omega

theorem dispatch_tape (hk : 128*rateUnit ≤ k) (hd : 128*rateUnit ≤ digit)
    (A B P g : ℕ) :
    ∃ d e, Allowance e ∧ ∀ x : Tape g,
      (x.size+2)^P * (F.dispatchTime k x.n + 2^x.n + 1) * 2^(A*Rounds.h x.n) ≤
        Edition2.budget g D.timeRate d e x ∧
      (x.size+2)^P * (F.dispatchSpace x.n + 2^x.n + 1) * 2^(B*Rounds.h x.n) ≤
        Edition2.budget g D.spaceRate d e x :=
  ⟨F.passDegree k P,dispatchLoss k digit A B,dispatch_allowance hk hd A B,
    fun x => F.dispatch_bounds k A B P (Nat.le_add_right x.n x.β)⟩

/-- Apply the compiled-program transfer with all rate calculations
already discharged. The caller supplies the actual program and its
finite work, memory, word-width and correctness proofs. -/
theorem middle_of_dispatch (hk : 128*rateUnit ≤ k) (hd : 128*rateUnit ≤ digit)
    {g A B P : ℕ} {result : Tape g → RAM.Flow.Mem} {H T V : Tape g → ℕ}
    (code : Write (Tape.scope g H) result T)
    (time : ∀ x, T x ≤ (x.size+2)^P * (F.dispatchTime k x.n + 2^x.n + 1) * 2^(A*Rounds.h x.n))
    (space : ∀ x, H x ≤ (x.size+2)^P * (F.dispatchSpace x.n + 2^x.n + 1) * 2^(B*Rounds.h x.n))
    (width : Poly Tape.size V) (ok : ∀ x : Tape g, x.Finished (result x) (V x)) :
    Middle D := by
  obtain ⟨d,e,loss,cap⟩ := F.dispatch_tape hk hd A B P g
  exact middle_of_write (d:=d) loss code (fun x => (time x).trans (cap x).1)
    (fun x => (space x).trans (cap x).2) width ok

end Fixed
end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Fixed.dispatch_tape
#print axioms MSSC.Edition2.Profile.Fixed.middle_of_dispatch
