module

public import ChainRecovery.Solver

/-!
# A uniform sequence of trees with leading coefficient one quarter
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

namespace Tuning

def tuned (l : ℕ) : Tuning where
  L := l+2
  δ := 1 / (((l+2)*(l+3)^2:ℕ):ℝ)
  N := ((l+2)*(l+3)^2)^2
  hL := by omega
  hδ := by positivity
  hN := by
    rw [Nat.cast_pow, div_pow, one_pow, mul_one_div, div_self (by positivity)]

theorem quadratic_term (l : ℕ) :
    2/(tuned l).L + 6*((tuned l).L+1)*(tuned l).rate = 8/((l+2:ℕ):ℝ) := by
  simp only [rate, tuned]
  have he : ((l+3:ℕ):ℝ) = ((l+2:ℕ):ℝ)+1 := by push_cast; ring
  rw [Nat.cast_mul,Nat.cast_pow,he]
  field_simp
  ring

theorem eventually_small {ε : ℝ} (he : 0 < ε) :
    ∃ l N : ℕ, ∀ n ≥ N, l ≤ n ∧ (tuned l).bound n + 1 ≤ (1/4+ε)*(n:ℝ)^2 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (16 / ε)
  let t := tuned l
  let K : ℝ := 2^t.N + 6*(t.L+1)*t.blockSize
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K+1)/ε)
  refine ⟨l,max N (l+2),?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hq : 2/t.L + 6*(t.L+1)*t.rate ≤ ε/2 := by
    refine (quadratic_term l).le.trans ?_
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ((l+2:ℕ):ℝ))).mpr
    push_cast
    linarith [(div_lt_iff₀ he).mp hl]
  have hli : K + 1 ≤ ε/2*n := by
    have h := hN.trans_le (Nat.cast_le.mpr hn₁)
    linarith [(div_lt_iff₀ he).mp h]
  refine ⟨by omega, ?_⟩
  change (n:ℝ)^2/4 + (2/t.L + 6*(t.L+1)*t.rate)*n^2 + K*n + 1 ≤ _
  linarith only [hn', mul_le_mul_of_nonneg_right hq (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right hli (Nat.cast_nonneg n)]

theorem best_tree (n : ℕ) :
    ∃ T : Tree n (Matrix n), ∀ f : Table n, Legal f →
      Correct T f ∧ ∀ l ≤ n, (T.cost f : ℝ) ≤ (tuned l).bound n + 1 := by
  obtain ⟨a,_,ha⟩ := exists_min_image (Iic n) (fun l => (tuned l).bound n)
    ⟨n,mem_Iic.mpr le_rfl⟩
  obtain ⟨T,hT⟩ := (tuned a).solver n
  refine ⟨T,?_⟩
  intro f hf
  obtain ⟨ho,hc⟩ := hT f hf
  exact ⟨ho,fun l hl => hc.trans (add_le_add_left (ha l (mem_Iic.mpr hl)) 1)⟩

end Tuning

/-- A single choice of strategy for each size works simultaneously for every
positive tolerance and every legal real-valued oracle. -/
theorem upper :
    ∃ T : (n : ℕ) → Tree n (Matrix n),
      (∀ n (f : Table n), Legal f → Correct (T n) f) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ f : Table n, Legal f →
        ((T n).cost f : ℝ) ≤ (1/4+ε)*(n:ℝ)^2 := by
  choose T hT using Tuning.best_tree
  refine ⟨T,fun n f hf => (hT n f hf).1,?_⟩
  intro ε he
  obtain ⟨l,N,hN⟩ := Tuning.eventually_small he
  refine ⟨N,?_⟩
  intro n hn f hf
  obtain ⟨hl,h⟩ := hN n hn
  exact ((hT n f hf).2 l hl).trans h

end ChainRecovery
