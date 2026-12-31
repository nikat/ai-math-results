import MSSC.ProfileRateLetter

/-! The local inequalities hold with an arbitrary fixed polynomial
margin. The two middle comparisons use the finite multinomial itself. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample

variable (s : Sample D)

def factorPoly (c : ℕ) := (s.L+2)^c
def discounted : ℝ := (s.left:ℝ) / 2^s.r

theorem factor_pos (c : ℕ) : 0 < s.factorPoly c := by unfold factorPoly; positivity

theorem discounted_pos : 0 < s.discounted := by have := s.left_pos; unfold discounted; positivity

theorem poly_log (c : ℕ) : lg (s.factorPoly c) ≤ c * bill s.L := by
  rw [factorPoly,lg_power,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (lg_plus s.L).2.1 (by positivity)

theorem log_discount :
    |lg s.discounted - s.N*((recipe D).HZ.val-(recipe D).r)| ≤ 4*bill s.L := by
  have := s.left_pos
  rw [discounted,lg_div (by positivity) (by positivity),lg_pow,r,Nat.cast_mul,
    mul_sub,sub_sub_sub_comm,sub_self,sub_zero]
  exact s.log_left

def localChecks (c : ℕ) : Prop :=
  (s.factorPoly c:ℝ) < s.Q ∧
  s.localR * s.factorPoly c < s.discounted ∧
  s.discounted * s.factorPoly c < s.localM ∧
  (s.scanCount:ℝ)*s.Q*s.factorPoly c < 2^(s.r + s.omegaWidth) ∧
  s.rowCount * s.factorPoly c < 2^s.xiWidth

theorem local_entropy :
    lg s.localR < H s.z1 s.z2 s.z3 - s.r ∧ H s.z1 s.z2 s.z3 - s.r < lg s.localM := by
  have p := Nat.cast_pos (α:=ℝ) |>.mpr s.hN
  have a := mul_lt_mul_of_pos_left s.cond.2.2.1 p
  have b := mul_lt_mul_of_pos_left s.cond.2.2.2.1 p
  simp only [Recipe.HZ,Formula.val_ent,mul_sub] at a b
  simp only [s.localM_log,s.localR_log,z1,z2,z3,Nat.cast_mul,H_scale,r]
  exact ⟨a,b⟩

theorem local_bounds (D : Design) (valid : D ∈ designs) (c : ℕ) :
    ∃ N₀ : ℕ, ∀ s : Sample D, N₀ ≤ s.N → s.localChecks c := by
  have h := (all_profiles valid (show 0 ≤ (0:ℕ) from le_rfl) le_rfl).1
  obtain ⟨a,u⟩ := fixed_gap (D:=D) h.2.1 c
  obtain ⟨b,v⟩ := fixed_gap (D:=D) h.2.2.1 c
  obtain ⟨d,w⟩ := fixed_gap (D:=D) h.2.2.2.1 c
  obtain ⟨e,y⟩ := fixed_gap (D:=D) h.2.2.2.2.1 c
  obtain ⟨f,z⟩ := fixed_gap (D:=D) h.2.2.2.2.2 c
  refine ⟨a+b+d+e+f,fun s hs => ?_⟩
  have p : (0:ℝ) < s.factorPoly c := Nat.cast_pos.mpr (s.factor_pos c)
  have q := abs_le.mp s.log_Q
  have g := abs_le.mp s.log_discount
  have k := s.poly_log c
  have t := two_le_bill s.L
  have u' := u s (by omega)
  have v' := v s (by omega)
  have w' := w s (by omega)
  have y' := y s (by omega)
  have z' := z s (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (lg_lt_iff p s.Q_pos).mp
    linarith only [q.1,k,u',t]
  · apply (lg_lt_iff (mul_pos s.localR_pos p) s.discounted_pos).mp
    rw [lg_mul s.localR_pos p,s.localR_log]
    linarith only [g.1,k,v',t]
  · apply (lg_lt_iff (mul_pos s.discounted_pos p) s.localM_pos).mp
    rw [lg_mul s.discounted_pos p,s.localM_log]
    linarith only [g.2,k,w',t]
  · have x : (0:ℝ) < s.scanCount := Nat.cast_pos.mpr s.scan_pos
    apply (lg_lt_iff (mul_pos (mul_pos x s.Q_pos) p) (by positivity)).mp
    rw [lg_mul (mul_pos x s.Q_pos) p,lg_mul x s.Q_pos,lg_pow,Nat.cast_add,r,omegaWidth,
      Nat.cast_mul,Nat.cast_mul]
    linarith only [(abs_le.mp s.log_scan).2,q.2,k,y']
  · have x : (0:ℝ) < s.rowCount := Nat.cast_pos.mpr s.row_pos
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply (lg_lt_iff (mul_pos x p) (by positivity)).mp
    rw [lg_mul x p,lg_pow,xiWidth,Nat.cast_mul]
    linarith only [(abs_le.mp s.log_row).2,k,z',t]

end Sample

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.local_bounds
