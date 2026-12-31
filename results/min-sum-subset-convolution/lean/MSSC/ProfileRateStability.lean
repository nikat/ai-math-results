import MSSC.ProfileRateNear

/-! Rounding the partition changes each of its entropy terms by a
uniformly controlled amount, including profiles on the boundary. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample
variable (s : Sample D)

private theorem gap_up {a b : ℝ} (h : b ≤ a ∧ a ≤ b+s.delta) :
    |a-b| ≤ s.delta := by
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith only [h.2]

private theorem gap_down {a b : ℝ} (h : a ≤ b ∧ b < a+1) :
    |a-b| ≤ s.delta := by
  rw [abs_sub_comm]
  exact s.gap_up ⟨h.1,by linarith only [s.two_delta,h.2]⟩

theorem gapA : |s.q.A - s.p.A| ≤ s.delta :=
  s.gap_up s.deviations.1

theorem gapB : |s.q.B - s.p.B| ≤ s.delta :=
  s.gap_up s.deviations.2.1

theorem gapC : |s.q.C - s.p.C| ≤ s.delta :=
  s.gap_up s.deviations.2.2

theorem gapx : |s.q.x - s.p.x| ≤ s.delta :=
  s.gap_down s.rounded.x

theorem gapy : |s.q.y - s.p.y| ≤ s.delta :=
  s.gap_down s.rounded.y

theorem gapz : |s.q.z - s.p.z| ≤ s.delta :=
  s.gap_down s.rounded.z

theorem gapt : |s.q.t - s.p.t| ≤ s.delta :=
  s.gap_down s.rounded.t

theorem gapl : |s.q.l - s.p.l| ≤ s.delta :=
  by
    rw [abs_sub_comm]
    refine s.gap_up ⟨s.rounded.l.1,?_⟩
    have h : (s.N:ℝ) ≤ s.L := Nat.cast_le.mpr s.Lge
    unfold delta
    linarith only [s.rounded.l.2,h]

theorem nearA : Near (D:=D) (fun s => s.q.A) (fun s => s.p.A) := Near.short gapA
theorem nearB : Near (D:=D) (fun s => s.q.B) (fun s => s.p.B) := Near.short gapB
theorem nearC : Near (D:=D) (fun s => s.q.C) (fun s => s.p.C) := Near.short gapC
theorem nearx : Near (D:=D) (fun s => s.q.x) (fun s => s.p.x) := Near.short gapx
theorem neary : Near (D:=D) (fun s => s.q.y) (fun s => s.p.y) := Near.short gapy
theorem nearz : Near (D:=D) (fun s => s.q.z) (fun s => s.p.z) := Near.short gapz
theorem neart : Near (D:=D) (fun s => s.q.t) (fun s => s.p.t) := Near.short gapt
theorem nearl : Near (D:=D) (fun s => s.q.l) (fun s => s.p.l) := Near.short gapl
theorem neara : Near (D:=D) (fun s => s.q.a) (fun s => s.p.a) := nearA.add nearC
theorem nearm : Near (D:=D) (fun s => s.q.m) (fun s => s.p.m) := (nearA.add nearB).add nearC
theorem neard : Near (D:=D) (fun s => s.q.d) (fun s => s.p.d) := (nearx.add neary).add nearz
theorem nearn : Near (D:=D) (fun s => s.q.n) (fun s => s.p.n) := Near.same fun s => s.rounded.n

private theorem two_gaps {x a y b : ℝ} (h : |x-a| ≤ s.delta) (h' : |y-b| ≤ s.delta) :
    |(x+y)-(a+b)| ≤ 2*s.delta := by
  rw [two_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h h')

private theorem twice {x : ℝ} (h : |x| ≤ s.delta) : |x| ≤ 2*s.delta := by
  rw [two_mul]
  exact h.trans (le_add_of_nonneg_left s.delta_pos)

private theorem entropy_gap {x y z i j k : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (u : x+y+z ≤ (s.n:ℝ)) (v : i+j+k ≤ (s.n:ℝ))
    (a : |x-i| ≤ 2*s.delta) (b : |y-j| ≤ 2*s.delta) (c : |z-k| ≤ 2*s.delta) :
    |H x y z - H i j k| ≤ 14*s.error := by
  have h := H_close hx hy hz hi hj hk u v a b c
  have r := mul_le_mul_of_nonneg_right (show 6*(2*s.delta)+4 ≤ 14*s.delta by
    linarith only [s.two_delta]) (show 0 ≤ bill s.n by linarith [two_le_bill s.n])
  rw [mul_assoc 14] at r
  exact (h.trans r).trans (mul_le_mul_of_nonneg_left s.first (by norm_num))

private theorem head {p : Mass} (h : Nonnegative p) (u : p.m+p.d ≤ s.n) :
    p.A+p.B+p.C ≤ s.n := by
  unfold Mass.m Mass.d at u
  linarith only [u,h.x,h.y,h.z]

private theorem tail {p : Mass} (h : Nonnegative p) (u : p.m+p.d ≤ s.n) :
    p.x+p.y+p.z ≤ s.n := by
  unfold Mass.m Mass.d at u
  linarith only [u,h.A,h.B,h.C]

private theorem zeros : |(0:ℝ)-0| ≤ 2*s.delta := by
  simp only [sub_zero,abs_zero]
  exact mul_nonneg (by norm_num) s.delta_pos

theorem near_hg : Near (D:=D) (fun s => s.q.hg) (fun s => s.p.hg) := by
  refine ⟨14,by norm_num,fun s => ?_⟩
  have e := s.ref.toNonnegative
  exact s.entropy_gap s.nn.A s.nn.B s.nn.C
    e.A e.B e.C
    (s.head s.nn s.boundsQ) (s.head e s.boundsP)
    (s.twice s.gapA) (s.twice s.gapB) (s.twice s.gapC)

theorem near_hy : Near (D:=D) (fun s => s.q.hy) (fun s => s.p.hy) := by
  refine ⟨14,by norm_num,fun s => ?_⟩
  have e := s.ref.toNonnegative
  exact s.entropy_gap s.nn.x s.nn.y s.nn.z
    e.x e.y e.z
    (s.tail s.nn s.boundsQ) (s.tail e s.boundsP)
    (s.twice s.gapx) (s.twice s.gapy) (s.twice s.gapz)

theorem near_b0 : Near (D:=D) (fun s => s.q.b0) (fun s => s.p.b0) := by
  refine ⟨14,by norm_num,fun s => ?_⟩
  have e := s.ref.toNonnegative
  exact s.entropy_gap s.nn.B (add_nonneg s.nn.A s.nn.C) le_rfl
    e.B (add_nonneg e.A e.C) le_rfl
    (by unfold Mass.a; linarith only [s.head s.nn s.boundsQ]) (by unfold Mass.a; linarith only [s.head e s.boundsP])
    (s.twice s.gapB) (s.two_gaps s.gapA s.gapC) s.zeros

theorem near_s0 : Near (D:=D) (fun s => s.q.s0) (fun s => s.p.s0) := by
  refine ⟨14,by norm_num,fun s => ?_⟩
  have e := s.ref.toNonnegative
  exact s.entropy_gap (add_nonneg s.nn.x s.nn.y) s.nn.z le_rfl
    (add_nonneg e.x e.y) e.z le_rfl
    (by linarith only [s.tail s.nn s.boundsQ]) (by linarith only [s.tail e s.boundsP])
    (s.two_gaps s.gapx s.gapy) (s.twice s.gapz) s.zeros

theorem near_xy : Near (D:=D) (fun s => s.q.xy) (fun s => s.p.xy) := by
  refine ⟨14,by norm_num,fun s => ?_⟩
  have e := s.ref.toNonnegative
  exact s.entropy_gap s.nn.x s.nn.y le_rfl
    e.x e.y le_rfl
    (by linarith only [s.tail s.nn s.boundsQ,s.nn.z]) (by linarith only [s.tail e s.boundsP,e.z])
    (s.twice s.gapx) (s.twice s.gapy) s.zeros

theorem near_m0 : Near (D:=D) (fun s => s.q.m0) (fun s => s.p.m0) :=
  (near_hg.times 2).sub (near_b0.add neara)

theorem near_ell_const (a b : ℕ) :
    Near (D:=D) (fun s => s.q.ell a b) (fun s => s.p.ell a b) :=
  ((nearm.mul (maskBase a b).val).sub (nearA.mul (lg ((a:ℝ)/scale)))).sub
    (nearC.mul (lg ((b:ℝ)/scale)))

theorem near_ell :
    Near (D:=D) (fun s => s.q.ell s.U s.V) (fun s => s.p.ell s.U s.V) := by
  have h := (near_ell_const (D:=D) (recipe D).nearA (recipe D).nearB).choose
    (near_ell_const outerA outerB) (fun s => central s.i s.l s.j)
  obtain ⟨c,hc,e⟩ := h
  refine ⟨c,hc,fun s => ?_⟩
  by_cases h' : central s.i s.l s.j <;> simpa [U,V,outerU,outerV,h'] using e s

end Sample

end
end MSSC.Edition2.Profile
