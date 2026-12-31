import MSSC.ProfileRateSlack

/-! Integer bounds for the complete list of finite charges. No limiting
notation occurs in the conclusion. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample
variable (s : Sample D)

def overhead (c : ℕ) := (s.L+2)^(c*s.b)
def within (a c d : ℕ) (x : ℝ) : Prop := x * s.overhead c ≤ (budget a d s.n:ℝ)

theorem overhead_pos (c : ℕ) : 0 < s.overhead c := by unfold overhead; positivity

theorem overhead_log (c : ℕ) :
    lg (s.overhead c) ≤ c * s.b * bill s.L := by
  rw [overhead,lg_power,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (lg_plus s.L).2.1 (by positivity)

theorem absorb_block (c : ℕ) {k : ℝ}
    (h : (k+c)*bill s.L ≤ slack*s.L) :
    k * s.error + lg (s.overhead c) ≤ k*s.delta*bill s.n + slack*s.n := by
  have a := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) s.b)
  have b := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr s.bl) slack_pos.le
  rw [Nat.cast_mul] at b
  unfold error
  linarith only [a,b,s.overhead_log c]

theorem absorb_poly {k : ℝ} {d : ℕ} (hk : 0 ≤ k) (hd : 3*k*s.delta+2 ≤ (d:ℝ)) :
    k*s.delta*bill s.n + 2 ≤ d * lg ((s.n:ℝ)+2) := by
  have p := lg_plus s.n
  have h := mul_le_mul_of_nonneg_left p.2.2 (mul_nonneg hk s.delta_pos)
  have g := mul_le_mul_of_nonneg_right hd (by linarith only [p.1])
  linarith only [p.1,h,g]

theorem absorb {c a d : ℕ} {k x : ℝ} (hk : 0 ≤ k) (hd : 3*k*s.delta+2 ≤ (d:ℝ))
    (h : (k+c)*bill s.L ≤ slack*s.L) (hx : s.logCap a k x) :
    s.within a c d x := by
  have u : (0:ℝ) < s.overhead c := Nat.cast_pos.mpr (s.overhead_pos c)
  have v : (0:ℝ) < budget a d s.n := Nat.cast_pos.mpr (budget_pos _ _ _)
  apply (lg_le_iff (mul_pos hx.1 u) v).mp
  rw [lg_mul hx.1 u,budget_log]
  linarith only [hx.2,s.absorb_block c h,s.absorb_poly hk hd,exponent_floor a s.n]

def Sized (s : Sample D) (c d : ℕ) : Prop :=
  s.checks (s.within D.timeRate c d) (s.within D.spaceRate c d)

/-- Any fixed polynomial per block is permitted. Choose a large enough
multiplier N once. The polynomial degree may depend on N, but not on
the input profile. This holds at every positive input size. -/
theorem finite_bounds (D : Design) (c : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ d : ℕ,
      ∀ s : Sample D, s.N = N → s.Sized c d := by
  obtain ⟨k,hk,e⟩ := finite_log_bounds D
  obtain ⟨m,hm⟩ := bill_sublinear (add_nonneg hk (Nat.cast_nonneg c)) slack_pos
  refine ⟨m,fun N hN => ?_⟩
  obtain ⟨d,hd⟩ := exists_nat_gt (3*k*((↑(N*scale):ℝ)+2)+2)
  refine ⟨d,fun s hs => ?_⟩
  have h₁ := (hm s.L (hN.trans (hs ▸ s.Lge))).le
  have h₂ : 3*k*s.delta+2 ≤ d := by rw [delta,L,hs]; exact hd.le
  exact checks_mono (fun _ => s.absorb hk h₂ h₁) (fun _ => s.absorb hk h₂ h₁) (e k le_rfl s)

end Sample

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.finite_bounds
