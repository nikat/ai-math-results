import MSSC.ProfileRateVariation

/-! A sample fixes an admissible sorted profile and a block scale.
All constants in comparisons across samples will be independent of
both of these choices. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass

structure Sample (D : Design) where
  N : ℕ
  i : ℕ
  l : ℕ
  j : ℕ
  hd : D ∈ designs
  hi : i ≤ l
  hl : l ≤ j
  hn : 0 < i+l+j
  hN : 0 < N

namespace Sample
variable {D : Design} (s : Sample D)

def n := s.i+s.l+s.j
def L := s.N*scale
def b := copies D s.N s.i s.l s.j
def p := ideal D s.i s.l s.j
def q := discrete D s.N s.i s.l s.j
def I := zoneI D s.N s.i s.l s.j
def J := zoneJ D s.N s.i s.l s.j
def Z := zoneL D s.N s.i s.l s.j
def X := roundedCount D Point.x s.i s.l s.j
def Y := roundedCount D Point.y s.i s.l s.j
def W := roundedCount D Point.z s.i s.l s.j
def U := outerU D s.i s.l s.j
def V := outerV D s.i s.l s.j

theorem ref : Reference D s.i s.l s.j s.p := reference s.hd s.hi s.hl s.hn
theorem rounded : Rounding s.p s.q s.N := rounding s.ref s.hn s.hN
theorem nn : Nonnegative s.q := discrete_nn _ _ _ _ _
theorem split : Partition (recipe D) s.q s.i s.l s.j := partition s.ref s.rounded
include s
theorem cond : (recipe D).localBounds := (all_profiles s.hd s.hi s.hl).1
theorem Lpos : 0 < s.L := Nat.mul_pos s.hN scale_pos
theorem Lge : s.N ≤ s.L := Nat.le_mul_of_pos_right _ scale_pos
theorem ql : s.q.l = (s.b : ℝ) * s.N := Nat.cast_mul _ _
theorem qn : s.q.n = s.n := rfl
theorem pn : s.p.n = s.n := s.ref.input

theorem bl : s.b * s.L ≤ s.n := by
  have h := (mul_le_mul_of_nonneg_right s.rounded.l.1
    (Nat.cast_nonneg (α:=ℝ) scale)).trans s.ref.limit
  rw [s.ql,s.pn,mul_assoc] at h
  unfold L
  exact_mod_cast h

theorem hlen : (recipe D).sumH < scale := by
  have h := s.cond.1
  unfold Recipe.shape at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem local_le : (recipe D).h1 ≤ scale ∧ (recipe D).h2 ≤ scale ∧ (recipe D).z3 ≤ scale := by
  have h := s.hlen
  unfold Recipe.sumH Recipe.sumZ Recipe.sumX at h
  unfold Recipe.h1 Recipe.h2
  omega

private theorem short {m : ℕ} (h : m ≤ scale) :
    0 ≤ m * (s.p.l-s.q.l) ∧ m * (s.p.l-s.q.l) ≤ (s.L:ℝ) := by
  have h₁ := s.rounded.l.1
  have h₂ := s.rounded.l.2
  have hp := sub_nonneg.mpr h₁
  refine ⟨by positivity,?_⟩
  have hg := mul_le_mul (Nat.cast_le.mpr h : (m:ℝ) ≤ scale)
    (by linarith only [h₂] : s.p.l-s.q.l ≤ s.N) hp (by positivity)
  simpa only [L,Nat.cast_mul,mul_comm] using hg

theorem deviations :
    (s.p.A ≤ s.q.A ∧ s.q.A ≤ s.p.A+(s.L+2)) ∧
    (s.p.B ≤ s.q.B ∧ s.q.B ≤ s.p.B+(s.L+2)) ∧
    (s.p.C ≤ s.q.C ∧ s.q.C ≤ s.p.C+(s.L+2)) := by
  have ha := s.short s.local_le.1
  have hb := s.short s.local_le.2.1
  have hc := s.short s.local_le.2.2
  have h₁ := s.ref.one.trans s.split.one.symm
  have h₂ := s.ref.two.trans s.split.two.symm
  have h₃ := s.ref.three.trans s.split.three.symm
  unfold Mass.p1 at h₁
  unfold Mass.p2 at h₂
  unfold Mass.p3 at h₃
  have a := s.rounded
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₁,ha.1,a.x.1,a.f.1]
  · linarith only [h₁,ha.2,a.x.2,a.f.2]
  · linarith only [h₂,hb.1,a.y.1]
  · linarith only [h₂,hb.2,a.y.2]
  · linarith only [h₃,hc.1,a.z.1]
  · linarith only [h₃,hc.2,a.z.2]

private theorem mass_le (m : Mass) (h : Nonnegative m) (v : Recipe)
    (a : m.p1 v = s.i) (b : m.p2 v = s.j) (c : m.p3 v = s.l) :
    m.m + m.d ≤ s.n := by
  unfold Mass.p1 at a
  unfold Mass.p2 at b
  unfold Mass.p3 at c
  simp only [Mass.m,Mass.d,n,Nat.cast_add]
  linarith only [a,b,c,h.f,mul_nonneg (Nat.cast_nonneg (α:=ℝ) v.h1) h.ln,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) v.h2) h.ln,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) v.z3) h.ln]

theorem boundsP : s.p.m + s.p.d ≤ s.n :=
  s.mass_le _ s.ref.toNonnegative _ s.ref.one s.ref.two s.ref.three

theorem boundsQ : s.q.m + s.q.d ≤ s.n :=
  s.mass_le _ s.nn _ s.split.one s.split.two s.split.three

theorem counts : s.I+s.J+s.Z+(s.X+s.Y+s.W) ≤ s.n := by
  have e : (s.I:ℝ)+s.J+s.Z+(s.X+s.Y+s.W:ℝ) ≤ s.n := s.boundsQ
  exact_mod_cast e

end Sample
end
end MSSC.Edition2.Profile
