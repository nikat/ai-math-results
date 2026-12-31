import MSSC.ProfileRateSample

namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample

variable (s : Sample D)
def delta : ℝ := (s.L:ℝ)+2
def error : ℝ := s.delta * bill s.n + s.b * bill s.L

theorem two_delta : 2 ≤ s.delta := by unfold delta; simp

theorem delta_pos : 0 ≤ s.delta := by unfold delta; positivity

theorem first : s.delta * bill s.n ≤ s.error := by
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith [two_le_bill s.L]))

theorem second : s.b * bill s.L ≤ s.error := by
  exact le_add_of_nonneg_left (mul_nonneg s.delta_pos (by linarith [two_le_bill s.n]))

theorem delta_le : s.delta ≤ s.error := by
  apply le_trans _ s.first
  exact le_mul_of_one_le_right s.delta_pos (by linarith [two_le_bill s.n])

theorem bill_le : bill s.n ≤ s.error := by
  apply le_trans _ s.first
  exact le_mul_of_one_le_left (by linarith [two_le_bill s.n]) (by linarith [s.two_delta])

theorem error_ge : 2 ≤ s.error := s.two_delta.trans s.delta_le
theorem error_nn : 0 ≤ s.error := s.delta_pos.trans s.delta_le

end Sample

/-- Uniform in both the scale multiplier and the profile. -/
def Near (f g : Sample D → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ s, |f s - g s| ≤ c * s.error

namespace Near

variable {f g u v : Sample D → ℝ}

theorem same (h : ∀ s, f s = g s) : Near f g :=
  ⟨0,le_rfl,by intro s; simp [h]⟩

theorem refl (f : Sample D → ℝ) : Near f f := same fun _ => rfl

theorem symm (h : Near f g) : Near g f := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun s => (abs_sub_comm _ _).trans_le (h s)⟩

theorem trans (h : Near f g) (k : Near g u) : Near f u := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨c+d,add_nonneg hc hd,fun s => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h s) (k s))

theorem add (h : Near f g) (k : Near u v) :
    Near (fun s => f s + u s) (fun s => g s + v s) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨c+d,add_nonneg hc hd,fun s => ?_⟩
  rw [add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h s) (k s))

theorem sub (h : Near f g) (k : Near u v) :
    Near (fun s => f s - u s) (fun s => g s - v s) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨c+d,add_nonneg hc hd,fun s => ?_⟩
  rw [add_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h s) (k s))

theorem mul (h : Near f g) (z : ℝ) :
    Near (fun s => f s * z) (fun s => g s * z) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c*|z|,by positivity,fun s => ?_⟩
  rw [← sub_mul,abs_mul,mul_right_comm c]
  exact mul_le_mul_of_nonneg_right (h s) (abs_nonneg z)

theorem times (h : Near f g) (z : ℝ) :
    Near (fun s => z * f s) (fun s => z * g s) := by
  simpa only [mul_comm z] using h.mul z

theorem positive (h : Near f g) :
    Near (fun s => max 0 (f s)) (fun s => max 0 (g s)) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun s => ?_⟩
  have r := abs_le.mp (h s)
  have t := mul_nonneg hc s.error_nn
  rw [abs_le]
  rcases le_total 0 (f s) with a|a <;> rcases le_total 0 (g s) with b|b <;>
    simp only [max_eq_right a,max_eq_right b,max_eq_left a,max_eq_left b] <;>
    constructor <;> linarith

theorem choose (h : Near f g) (k : Near u v) (p : Sample D → Prop) [DecidablePred p] :
    Near (fun s => if p s then f s else u s) (fun s => if p s then g s else v s) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  refine ⟨c+d,add_nonneg hc hd,fun s => ?_⟩
  rw [add_mul]
  by_cases e : p s <;> simp only [e, ↓reduceIte]
  · exact (h s).trans (le_add_of_nonneg_right (mul_nonneg hd s.error_nn))
  · exact (k s).trans (le_add_of_nonneg_left (mul_nonneg hc s.error_nn))

theorem short (h : ∀ s, |f s-g s| ≤ s.delta) : Near f g :=
  ⟨1,zero_le_one,fun s => by simpa using (h s).trans s.delta_le⟩

end Near

end
end MSSC.Edition2.Profile
