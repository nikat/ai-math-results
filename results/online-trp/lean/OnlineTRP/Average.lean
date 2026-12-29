module

public import OnlineTRP.Moments

/-!
# A finite cut law gives a feasible online decision

We prove the two one-request average inequalities for normalized data.
Homogeneity then transports them to absolute lengths and times. The final
selection uses only the known lists and requests at a phase checkpoint.
-/

@[expose] public section
noncomputable section

namespace OnlineTRP

variable {d c u z H R e : ℝ}

private theorem cKernel_one (hu : u ≤ 1) : cKernel 1 u = ψ (1+2*u) 1 := by
  unfold cKernel ψ debt
  rw [ite_eq_left hu, min_eq_right (by norm_num [B,V])]
  ring_nf

private theorem debt_mono (R : ℝ) (hdz : d ≤ z) : debt 1 R d ≤ debt 1 R z := by
  unfold debt
  apply max_le_max_left
  linarith only [mul_le_mul_of_nonneg_left hdz Bpos.le]

private theorem debt_small (hu : 1/2 ≤ u) (hd : d ≤ s) : debt 1 (1+2*u) d = 0 := by
  unfold debt
  apply max_eq_left
  norm_num [B, V, s] at *
  linarith

private theorem far_old (hu : u ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : mB 1 d < B*c) : cKernel 1 u ≤ oldScore 1 (1+2*u) d c := by
  have hmark : ¬mark 1 (1+2*u) d c := fun h => hc.not_ge h.1
  have hbt := tD_le_mB zero_lt_one hd hd1
  have ht : tD 1 d ≤ c := le_of_mul_le_mul_left (hbt.trans hc.le) Bpos
  have hb : bB 1 d ≤ B*c := (b_le_m zero_le_one).trans hc.le
  have hdebt := debt_mono (1+2*u) hd1
  unfold oldScore W cKernel
  rw [ite_eq_right hmark, min_eq_right hc.le, min_eq_right hb, min_eq_right ht,
    ite_eq_left hu, min_eq_right (by norm_num [B, V])]
  unfold bB
  linarith only [hdebt]

private theorem near_old (hu : 1/2 ≤ u) (hc : B*c ≤ mB 1 d) (hz : (c+d)/2 ≤ 1/2) :
    0 ≤ oldScore 1 (1+2*u) d c := by
  have hmark : mark 1 (1+2*u) d c := ⟨hc, by linarith⟩
  have hp : 0 ≤ pD 1 d := p_nonneg zero_le_one
  have ht : c ≤ tD 1 d := by
    unfold tD
    exact le_trans (by norm_num [s]; linarith) (le_max_left _ _)
  unfold oldScore W
  rw [ite_eq_left hmark, min_eq_left hc, min_eq_left ht]
  linarith only [min_le_left (B*c) (bB 1 d), hp]

private theorem bB_before (hd : 0 ≤ d) (hd1 : d ≤ 1) (hdc : d ≤ c)
    (hz : 1/2 ≤ (c+d)/2) : bB 1 d ≤ B*c := by
  rcases le_total (2*d) 1 with h | h
  · exact (bB_small zero_lt_one hd hd1 h).trans
      (mul_le_mul_of_nonneg_left (by linarith) Bpos.le)
  · rw [bB_large zero_lt_one hd hd1 h]
    norm_num [B]
    linarith

/-- The lower bound treats equality at the deadline as a missed visit. -/
private def middle (z d u : ℝ) : ℝ :=
  B*(2*z-d) - mB 1 d + B - 1 - max (2*z-d-tD 1 d) 0 -
    (if u ≤ z then tD 1 d - (2*z-d) + 2*u + debt 1 (1+2*u) d else 0)

private theorem middle_le (hd : 0 ≤ d) (hd1 : d ≤ 1) (hdc : d ≤ c)
    (hc : B*c ≤ mB 1 d) (hz : 1/2 ≤ (c+d)/2) :
    middle ((c+d)/2) d u ≤ oldScore 1 (1+2*u) d c := by
  have hb := bB_before hd hd1 hdc hz
  have hmin : min c (tD 1 d) = c - max (c - tD 1 d) 0 := by
    rcases le_total c (tD 1 d) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  unfold middle oldScore W
  rw [show 2*((c+d)/2)-d = c by ring, min_eq_left hc, min_eq_right hb, hmin]
  unfold bB
  by_cases h : u ≤ (c+d)/2
  · rw [ite_eq_left h]
    by_cases hm : mark 1 (1+2*u) d c
    · rw [ite_eq_left hm]
      have ht : d ≤ tD 1 d := le_max_right _ _
      have hp : 0 ≤ debt 1 (1+2*u) d := le_max_left _ _
      linarith only [hp, ht, hd, hm.2]
    · rw [ite_eq_right hm]
      exact le_of_eq (by ring)
  · have hm : mark 1 (1+2*u) d c := ⟨hc, by linarith⟩
    rw [ite_eq_right h, ite_eq_left hm]
    exact le_of_eq (by ring)

private theorem middle_low (hu : 1/2 ≤ u) (hd : d ≤ s) :
    aKernel z u ≤ middle z d u := by
  have hm : mB 1 d ≤ (2*B-1-V) - B*d := by
    unfold mB
    rw [mul_one (2*B-1-V)]
    apply max_le
    · norm_num [B, V, s] at *
      linarith only [hd]
    · exact min_le_right _ _
  have ht : tD 1 d = 2*s-d := by
    unfold tD
    rw [mul_one, max_eq_left (by linarith only [hd])]
  have hm' : max (2*z-d-(2*s-d)) 0 = 2*max (z-s) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero,
      show 2*(z-s) = 2*z-d-(2*s-d) by ring]
  unfold aKernel middle
  rw [ht, hm', debt_small hu hd]
  by_cases h : u ≤ z
  · rw [ite_eq_left h, ite_eq_left h]
    linarith only [hm]
  · rw [ite_eq_right h, ite_eq_right h]
    linarith only [hm]

/-- The penalty is a positive part of an affine function and vanishes at s. -/
private theorem debt_mix (hu : 1/2 ≤ u) (hsd : s ≤ d) (hdz : d ≤ z) :
    (z-s)*debt 1 (1+2*u) d ≤ (d-s)*debt 1 (1+2*u) z := by
  have hs : B*(1+s)-(1+2*u)*(B-V) ≤ 0 := by
    norm_num [B, V, s] at *
    linarith only [hu]
  have hd : 0 ≤ d-s := sub_nonneg.mpr hsd
  have hz : 0 ≤ z-s := sub_nonneg.mpr (hsd.trans hdz)
  unfold debt
  rw [mul_max_of_nonneg _ _ hz, mul_zero]
  apply max_le
  · exact mul_nonneg hd (le_max_left _ _)
  · have h := mul_le_mul_of_nonneg_left
      (le_max_right (0:ℝ) (B*(1+z)-(1+2*u)*(B-V))) hd
    have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdz) hs
    linarith only [h, h']

private theorem base_mix (hsd : s ≤ d) (hdz : d ≤ z) :
    (z-d)*(B*(2*z-1)+V) + (d-s)*min (B*(2*z-1)+V) (B*z-1)
    ≤ (z-s)*(B*(2*z-d) - mB 1 d + B - 1) := by
  have hd : 0 ≤ d-s := sub_nonneg.mpr hsd
  have hz : 0 ≤ z-s := sub_nonneg.mpr (hsd.trans hdz)
  have hA : B*(2*z-1)+V ≤ B*(2*z-s)-1 := by
    norm_num [B, V, s]
    linarith
  unfold mB
  rw [mul_one, mul_one, mul_one]
  rcases le_total B (min ((2*B-2)-(B-2)*d) ((2*B-1-V)-B*d)) with h | h
  · rw [max_eq_right h]
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (B*(2*z-1)+V) (B*z-1)) hd
    have h₂ := mul_le_mul_of_nonneg_left
      (min_le_right ((2*B-2)-(B-2)*d) ((2*B-1-V)-B*d)) hz
    linarith only [h₁,h₂]
  · rw [max_eq_left h]
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right (B*(2*z-1)+V) (B*z-1)) hd
    have h₂ := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hdz)
    linarith only [h₁,h₂]

private theorem middle_high (hu : 1/2 ≤ u) (hsd : s ≤ d) (hdz : d ≤ z) :
    (z-d)*aKernel z u + (d-s)*cKernel z u ≤ (z-s)*middle z d u := by
  have ht : tD 1 d = d := max_eq_right (by linarith only [hsd])
  have hmix := base_mix hsd hdz
  unfold aKernel cKernel middle
  rw [ht, max_eq_left (by linarith only [hdz,hsd] : 0 ≤ z-s),
    max_eq_left (by linarith only [hdz] : 0 ≤ 2*z-d-d)]
  by_cases h : u ≤ z
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    linarith only [hmix, debt_mix hu hsd hdz]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    have hh := mul_nonneg (sub_nonneg.mpr hsd)
      (show 0 ≤ debt 1 (1+2*u) z from le_max_left _ _)
    linarith only [hmix,hh]

namespace Law

variable {ι : Type*} [Fintype ι] (l : Law ι)

/-- The two moment inequalities at the job's threshold suffice for every old visit. -/
theorem old_score (hd : 0 ≤ d) (hd1 : d ≤ 1) (hdc : d ≤ c)
    (h1 : 0 ≤ l.C 1)
    (ha : 1/2 ≤ (c+d)/2 → (c+d)/2 ≤ 1 → 0 ≤ l.A ((c+d)/2))
    (hc : s ≤ (c+d)/2 → (c+d)/2 ≤ 1 → 0 ≤ l.C ((c+d)/2)) :
    0 ≤ l.avg (fun u => oldScore 1 (1+2*u) d c) := by
  by_cases hm : B*c ≤ mB 1 d
  · rcases le_total ((c+d)/2) (1/2) with hz | hz
    · exact l.avg_nonneg (fun _ hu _ => near_old hu hm hz)
    have hdz : d ≤ (c+d)/2 := by linarith
    have hz1 : (c+d)/2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ Bpos
      linarith only [hm, m_return hd1]
    have hA := ha hz hz1
    rw [← l.avg_aKernel] at hA
    refine le_trans ?_ (l.avg_mono (f := middle ((c+d)/2) d)
      fun _ _ _ => middle_le hd hd1 hdc hm hz)
    rcases le_or_gt d s with h | h
    · exact hA.trans (l.avg_mono fun _ hu _ => middle_low hu h)
    · have hC := hc (h.le.trans hdz) hz1
      rw [← l.avg_cKernel] at hC
      exact l.avg_mix (sub_nonneg.mpr hdz) (sub_nonneg.mpr h.le)
        (sub_pos.mpr (h.trans_le hdz)) hA hC (fun _ hu _ => middle_high hu h.le hdz)
  · rw [← l.avg_cKernel] at h1
    exact h1.trans (l.avg_mono fun _ _ hu => far_old hu hd hd1 (lt_of_not_ge hm))

end Law

/-- Concavity in the activation time reduced to a positive part. -/
private theorem fresh_interp (R : ℝ) (he : 1 ≤ e) (heu : e ≤ 127/100) :
    (127/100-e)*ψ R 1 + (e-1)*ψ R (127/100) ≤ (27/100)*ψ R e := by
  have h0 : 0 ≤ 127/100-e := sub_nonneg.mpr heu
  have h1 : 0 ≤ e-1 := sub_nonneg.mpr he
  let q (x : ℝ) := 2*B*x - R*(B-V)
  change (127/100-e)*(B*1-R-max 0 (q 1)) + (e-1)*(B*(127/100)-R-max 0 (q (127/100))) ≤
    (27/100)*(B*e-R-max 0 (q e))
  rcases le_total 0 (q e) with h | h
  · rw [max_eq_right h]
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (q 1)) h0
    have h3 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (q (127/100))) h1
    have hid : (127/100-e)*q 1 + (e-1)*q (127/100) = (27/100)*q e := by
      unfold q
      ring
    linarith only [h2,h3,hid]
  · rw [max_eq_left h]
    have h2 := mul_nonneg h0 (le_max_left (0:ℝ) (q 1))
    have h3 := mul_nonneg h1 (le_max_left (0:ℝ) (q (127/100)))
    linarith only [h2,h3]

private theorem fresh_endpoint (u : ℝ) :
    ψ (1+2*u) 1 + B*(27/100) -
    (B-V)*(2*(788/1000)*(if u ≤ 788/1000 then 1 else 0) -
      (if u ≤ 788/1000 then 2*u else 0)) ≤ ψ (1+2*u) (127/100) := by
  let q := (788/1000:ℝ)
  have h : max 0 (2*B*(127/100)-(1+2*u)*(B-V)) ≤
      (B-V)*(2*q*(if u ≤ q then 1 else 0)-(if u ≤ q then 2*u else 0)) := by
    apply max_le
    · by_cases hu : u ≤ q
      · rw [ite_eq_left hu, ite_eq_left hu]
        exact mul_nonneg (by norm_num [B,V]) (by linarith)
      · rw [ite_eq_right hu, ite_eq_right hu]
        simp
    · by_cases hu : u ≤ q
      · rw [ite_eq_left hu, ite_eq_left hu]
        norm_num [B,V,q]
        linarith
      · rw [ite_eq_right hu, ite_eq_right hu]
        norm_num [B,V,q] at *
        linarith
  unfold ψ
  dsimp only [q] at h
  linarith only [h, le_max_left (0:ℝ) (2*B*1-(1+2*u)*(B-V))]

namespace Law

variable {ι : Type*} [Fintype ι] (l : Law ι)

theorem fresh_score (he : 1 ≤ e) (h1 : 0 ≤ l.C 1)
    (hq : (B-V)*(2*(788/1000)*l.F (788/1000) - l.L (788/1000)) ≤ B*(27/100)) :
    0 ≤ l.avg (fun u => freshScore 1 (1+2*u) e) := by
  by_cases h : 100*e ≤ 127*1
  · simp only [freshScore, ite_eq_left h]
    have hleft : 0 ≤ l.avg (fun u => ψ (1+2*u) 1) := by
      rw [← l.avg_cKernel] at h1
      exact h1.trans (l.avg_mono (fun _ _ hu => (cKernel_one hu).le))
    have hright : 0 ≤ l.avg (fun u => ψ (1+2*u) (127/100)) := by
      have hm : 0 ≤ l.avg (fun u => ψ (1+2*u) 1) + B*(27/100) -
          (B-V)*(2*(788/1000)*l.F (788/1000) - l.L (788/1000)) := by
        linarith only [hleft,hq]
      unfold F L at hm
      rw [← l.avg_mul, ← l.avg_sub, ← l.avg_mul, ← l.avg_const (B*(27/100)),
        ← l.avg_add, ← l.avg_sub] at hm
      exact hm.trans (l.avg_mono (fun u _ _ => fresh_endpoint u))
    have heu : e ≤ 127/100 := by linarith only [h]
    exact l.avg_mix (sub_nonneg.mpr heu) (sub_nonneg.mpr he)
      (by norm_num : (0:ℝ) < 27/100) hleft hright (fun _ _ _ => fresh_interp _ he heu)
  · simp only [freshScore, ite_eq_right h, avg_const, le_refl]

end Law

/-! Homogeneity of the score in the phase start, next start and job data. -/

private theorem scale_mB (hH : 0 < H) (d : ℝ) : mB H (H*d) = H*mB 1 d := by
  unfold mB
  rw [mul_max_of_nonneg _ _ hH.le, mul_min_of_nonneg _ _ hH.le]
  ring_nf

private theorem scale_pD (hH : 0 < H) (d : ℝ) : pD H (H*d) = H*pD 1 d := by
  unfold pD
  rw [mul_min_of_nonneg _ _ hH.le, mul_max_of_nonneg _ _ hH.le,
    mul_min_of_nonneg _ _ hH.le]
  ring_nf

private theorem scale_tD (hH : 0 < H) (d : ℝ) : tD H (H*d) = H*tD 1 d := by
  unfold tD
  rw [mul_max_of_nonneg _ _ hH.le]
  ring_nf

private theorem scale_W (hH : 0 < H) (d c : ℝ) : W H (H*d) (H*c) = H*W 1 d c := by
  have hb : bB H (H*d) = H*bB 1 d := by
    unfold bB
    rw [scale_mB hH, scale_pD hH]
    ring
  unfold W
  rw [scale_mB hH, scale_tD hH, hb, mul_add, mul_sub,
    mul_min_of_nonneg _ _ hH.le, mul_min_of_nonneg _ _ hH.le, mul_min_of_nonneg _ _ hH.le]
  ring_nf

theorem scale_oldScore (hH : 0 < H) (R d c : ℝ) :
    oldScore H (H*R) (H*d) (H*c) = H*oldScore 1 R d c := by
  have hm : mark H (H*R) (H*d) (H*c) ↔ mark 1 R d c := by
    unfold mark
    rw [scale_mB hH, mul_left_comm B, ← mul_add, show H*R-H=H*(R-1) by ring,
      mul_le_mul_iff_right₀ hH, mul_le_mul_iff_right₀ hH]
  have hx : debt H (H*R) (H*d) = H*debt 1 R d := by
    unfold debt
    rw [mul_max_of_nonneg _ _ hH.le]
    ring_nf
  unfold oldScore
  rw [scale_W hH, scale_pD hH, scale_tD hH, hx]
  by_cases h : mark 1 R d c
  · rw [ite_eq_left h, ite_eq_left (hm.mpr h)]
    ring
  · rw [ite_eq_right h, ite_eq_right (mt hm.mp h)]
    ring

theorem scale_freshScore (hH : 0 < H) (R e : ℝ) :
    freshScore H (H*R) (H*e) = H*freshScore 1 R e := by
  have ht : 100*(H*e) ≤ 127*H ↔ 100*e ≤ (127:ℝ)*1 := by
    rw [mul_left_comm 100, mul_comm 127 H, mul_one, mul_le_mul_iff_right₀ hH]
  unfold freshScore
  by_cases h : 100*e ≤ (127:ℝ)*1
  · rw [ite_eq_left h, ite_eq_left (ht.mpr h)]
    unfold ψ
    rw [mul_sub H, mul_max_of_nonneg _ _ hH.le]
    ring_nf
  · rw [ite_eq_right h, ite_eq_right (mt ht.mp h), mul_zero]

namespace Law

variable {ι : Type*} [Fintype ι] (l : Law ι)

theorem avg_sum {J : Type*} (t : Finset J) (w : J → ℝ) (f : J → ℝ → ℝ) :
    l.avg (fun u => ∑ i ∈ t, w i * f i u) = ∑ i ∈ t, w i * l.avg (f i) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem exists_nonnegative {f : ℝ → ℝ} (h : 0 ≤ l.avg f) :
    ∃ u, 1/2 ≤ u ∧ u ≤ 1 ∧ 0 ≤ f u := by
  have hn : (∑ i, l.p i) ≠ 0 := by rw [l.mass]; exact one_ne_zero
  obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ (fun i => f (l.u i)) ⟨x,hx⟩
  refine ⟨l.u y, l.lo y, l.hi y, ?_⟩
  calc
    0 ≤ l.avg f := h
    _ ≤ l.avg (fun _ => f (l.u y)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi) (l.pos i)
    _ = _ := l.avg_const _

end Law

/-- A good next start exists using only the old job list and early activation data.
The law may depend on the finite set of route thresholds, but not on future requests. -/
theorem exists_good_cut {J : Type*} (U N : Finset J) (w d c e : J → ℝ) (H : ℝ)
    (hH : 0 < H) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i ∈ U, 0 ≤ d i ∧ d i ≤ H ∧ d i ≤ c i)
    (he : ∀ i ∈ N, H < e i) (law : HasCutLaws) :
    ∃ R, 2*H ≤ R ∧ R ≤ 3*H ∧
      0 ≤ (∑ i ∈ U, w i * oldScore H R (d i) (c i)) +
        (∑ i ∈ N, w i * freshScore H R (e i)) := by
  classical
  let z (i : J) := (c i / H + d i / H) / 2
  obtain ⟨ι, inst, l, ha, hc, h1, hq⟩ := law (U.image z)
  let old (i : J) (u : ℝ) := oldScore H (H*(1+2*u)) (d i) (c i)
  let fresh (i : J) (u : ℝ) := freshScore H (H*(1+2*u)) (e i)
  have hold : ∀ i ∈ U, 0 ≤ l.avg (old i) := by
    intro i hi
    obtain ⟨h0, hl, hr⟩ := hd i hi
    have hz : z i ∈ U.image z := Finset.mem_image_of_mem z hi
    have hm := l.old_score (div_nonneg h0 hH.le) ((div_le_one hH).mpr hl)
      (div_le_div_of_nonneg_right hr hH.le) h1 (ha (z i) hz) (hc (z i) hz)
    have hm' := mul_nonneg hH.le hm
    rw [← l.avg_mul] at hm'
    simp only [← scale_oldScore hH, mul_div_cancel₀ _ hH.ne'] at hm'
    exact hm'
  have hfresh : ∀ i ∈ N, 0 ≤ l.avg (fresh i) := by
    intro i hi
    have hm := l.fresh_score ((one_le_div hH).mpr (he i hi).le) h1 hq
    have hm' := mul_nonneg hH.le hm
    rw [← l.avg_mul] at hm'
    simp only [← scale_freshScore hH, mul_div_cancel₀ _ hH.ne'] at hm'
    exact hm'
  have htot : 0 ≤ l.avg (fun u =>
      (∑ i ∈ U, w i * old i u) + (∑ i ∈ N, w i * fresh i u)) := by
    rw [l.avg_add, l.avg_sum U w old, l.avg_sum N w fresh]
    exact add_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i) (hold i hi))
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i) (hfresh i hi))
  obtain ⟨u, hu, hu', hu''⟩ := l.exists_nonnegative htot
  exact ⟨H*(1+2*u), by linarith only [mul_le_mul_of_nonneg_left hu hH.le],
    by linarith only [mul_le_mul_of_nonneg_left hu' hH.le], hu''⟩

end OnlineTRP
