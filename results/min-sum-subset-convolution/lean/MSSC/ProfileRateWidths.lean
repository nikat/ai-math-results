import MSSC.ProfileRateFactors

/-! Exact dimensions and clipped address length. The rounding condition
for the prefix holds before the cap by the number of addresses. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample
variable (s : Sample D)

def a := s.I+s.Z
def m := s.I+s.J+s.Z
def d := s.X+s.Y+s.W
def mp := s.m + s.b*(s.z1+s.z2+s.z3)
def k0 := s.X+s.Y + s.b*(s.x1+s.x2)
def w := width D s.i s.l s.j
def t := min (min s.w s.a) s.K.log2
def r := s.N*(recipe D).r
def phi := s.N*(recipe D).phi
def saved := s.N*(recipe D).W
def loose := s.a - s.t - s.b*s.saved
def free := roundedCount D Point.eta s.i s.l s.j

theorem a_eq : (s.a:ℝ) = s.q.a := by rw [a,Nat.cast_add]; rfl
theorem m_eq : (s.m:ℝ) = s.q.m := by simp only [m,Nat.cast_add]; rfl
theorem d_eq : (s.d:ℝ) = s.q.d := by simp only [d,Nat.cast_add]; rfl
theorem w_eq : (s.w:ℝ) = s.q.t := rfl

theorem mp_eq : (s.mp:ℝ) = s.q.mp (recipe D) := by
  rw [mp,Nat.cast_add,s.m_eq,Mass.mp,s.ql]
  simp only [Recipe.sumZ,z1,z2,z3,Nat.cast_mul,Nat.cast_add]
  ring

theorem k0_eq : (s.k0:ℝ) = s.q.k0 (recipe D) := by
  have u : (s.X:ℝ) = s.q.x := rfl
  have v : (s.Y:ℝ) = s.q.y := rfl
  simp only [k0,Mass.k0,s.ql,Recipe.sumX,x1,x2,Nat.cast_mul,Nat.cast_add,u,v]
  ring

theorem sizes :
    s.I+s.X+s.b*s.h1+s.free = s.i ∧
    s.J+s.Y+s.b*s.h2 = s.j ∧
    s.Z+s.W+s.b*s.z3 = s.l := by
  have u : (s.X:ℝ) = s.q.x := rfl
  have v : (s.Y:ℝ) = s.q.y := rfl
  have w : (s.W:ℝ) = s.q.z := rfl
  have i : (s.I:ℝ) = s.q.A := rfl
  have j : (s.J:ℝ) = s.q.B := rfl
  have k : (s.Z:ℝ) = s.q.C := rfl
  have f : (s.free:ℝ) = s.q.f := rfl
  refine ⟨?_,?_,?_⟩ <;> apply Nat.cast_injective (R:=ℝ) <;>
    simp only [h1,h2,z3,Nat.cast_add,Nat.cast_mul,u,v,w,i,j,k,f]
  · rw [← s.split.one,p1,s.ql]; ring
  · rw [← s.split.two,p2,s.ql]; ring
  · rw [← s.split.three,p3,s.ql]; ring

theorem m_le : s.m ≤ s.n := (Nat.le_add_right _ _).trans s.counts

theorem safe : s.t ≤ s.w ∧ s.t ≤ s.a ∧ 2^s.t ≤ s.K := by
  refine ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans
    (Nat.log2_self_le s.K_pos.ne')

theorem width_le : s.w ≤ s.a := by
  have e : s.p.a ≤ (s.a:ℝ) := by
    rw [s.a_eq]
    exact add_le_add s.deviations.1.1 s.deviations.2.2.1
  exact Nat.cast_le (α:=ℝ) |>.mp (s.rounded.t.1.trans (s.ref.prices.1.trans e))

theorem near_t : Near (D:=D) (fun s => (s.t:ℝ)) (fun s => s.p.t) := by
  obtain ⟨c,hc,h⟩ := near_K (D:=D)
  refine ⟨c+1,by positivity,fun s => ?_⟩
  change |(s.t:ℝ)-s.p.t| ≤ (c+1)*s.error
  rw [t,min_eq_left s.width_le,Nat.cast_min,add_mul,one_mul]
  have hi : (s.w:ℝ) ≤ s.p.t := s.rounded.t.1
  have lo : s.p.t < (s.w:ℝ)+1 := s.rounded.t.2
  have e := s.error_ge
  have m := mul_nonneg hc s.error_nn
  have k := (abs_le.mp (h s)).1
  have l := (lg_floor s.K_pos).2
  have u := s.ref.prices.2.1
  rw [abs_of_nonpos (sub_nonpos.mpr ((min_le_left _ _).trans hi)),neg_sub,
    sub_le_iff_le_add',← sub_le_iff_le_add]
  apply le_min <;> linarith only [lo,e,m,k,l,u]

theorem near_a : Near (D:=D) (fun s => (s.a:ℝ)) (fun s => s.p.a) :=
  (Near.same a_eq).trans neara
theorem near_m : Near (D:=D) (fun s => (s.m:ℝ)) (fun s => s.p.m) :=
  (Near.same m_eq).trans nearm
theorem near_d : Near (D:=D) (fun s => (s.d:ℝ)) (fun s => s.p.d) :=
  (Near.same d_eq).trans neard
theorem near_n : Near (D:=D) (fun s => (s.n:ℝ)) (fun s => s.p.n) :=
  Near.same fun s => s.pn.symm

theorem near_mp : Near (D:=D) (fun s => (s.mp:ℝ)) (fun s => s.p.mp (recipe D)) :=
  (Near.same mp_eq).trans (nearm.add (nearl.times (recipe D).sumZ))

theorem near_k0 : Near (D:=D) (fun s => (s.k0:ℝ)) (fun s => s.p.k0 (recipe D)) :=
  (Near.same k0_eq).trans ((nearx.add neary).add (nearl.times (recipe D).sumX))

theorem near_count (a : ℕ) : Near (D:=D) (fun s => (s.b:ℝ)*(s.N*a:ℕ))
    (fun s => s.p.l*a) := by
  refine (Near.same fun s => ?_).trans (nearl.mul a)
  rw [s.ql,Nat.cast_mul,mul_assoc]

theorem near_loose : Near (D:=D) (fun s => (s.loose:ℝ))
    (fun s => max 0 (s.p.a-s.p.t-s.p.l*(recipe D).W)) := by
  refine (Near.same fun s => ?_).trans
    (((near_a.sub near_t).sub (near_count (recipe D).W)).positive)
  change (↑(s.a-s.t-s.b*s.saved) : ℝ) = max 0 ((s.a:ℝ)-s.t-s.b*s.saved)
  by_cases h : s.b*s.saved ≤ s.a-s.t
  · rw [Nat.cast_sub h,Nat.cast_sub s.safe.2.1,Nat.cast_mul,max_eq_right]
    rw [← Nat.cast_sub s.safe.2.1,← Nat.cast_mul]
    exact sub_nonneg.mpr (Nat.cast_le.mpr h)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_left]
    rw [← Nat.cast_sub s.safe.2.1,← Nat.cast_mul]
    exact sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))

end Sample

end
end MSSC.Edition2.Profile
