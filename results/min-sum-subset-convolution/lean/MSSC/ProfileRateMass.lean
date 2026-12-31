import MSSC.ProfileRateChain

/-! Work and space in the original, uncancelled form. A mass has no
prescribed normalization. Its block coefficient l is the number of
copies of the integer local table, so for unit total mass l = λ/scale. -/

namespace MSSC.Edition2.Profile
noncomputable section

structure Mass where
  A : ℝ
  B : ℝ
  C : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ
  l : ℝ
  f : ℝ
  n : ℝ

namespace Mass
def ofRay (r : Ray) : Mass :=
  ⟨r .A,r .B,r .C,r .x,r .y,r .z,r .t,r .lam,r .eta,(full:ℝ)*r .count⟩

variable (p : Mass)
def a := p.A + p.C
def m := p.A+p.B+p.C
def d := p.x+p.y+p.z
def p1 (v : Recipe) := p.A+p.x+v.h1*p.l+p.f
def p2 (v : Recipe) := p.B+p.y+v.h2*p.l
def p3 (v : Recipe) := p.C+p.z+v.z3*p.l
def hp (v : Recipe) := H (p.p1 v) (p.p2 v) (p.p3 v)
def hg := H p.A p.B p.C
def hy := H p.x p.y p.z
def b0 := H p.B p.a 0
def s0 := H (p.x+p.y) p.z 0
def ac := H p.A p.C 0
def xy := H p.x p.y 0
def mp (v : Recipe) := p.m + v.sumZ*p.l
def k0 (v : Recipe) := p.x+p.y + v.sumX*p.l
def K (v : Recipe) := p.xy + p.l*v.HX.val
def cells (v : Recipe) := p.hg + p.l*v.HZ.val + p.s0
def task (v : Recipe) := p.hp v - p.hg - p.hy - p.l*v.HH.val
def splitCost (v : Recipe) := p.task v + p.l*v.Q.val
def m0 := 2*p.hg - (p.b0+p.a)
def ell (u w : ℕ) :=
  p.m * (maskBase u w).val - p.A*lg ((u:ℝ)/scale) - p.C*lg ((w:ℝ)/scale)

def Common (v : Recipe) (c T S : ℝ) : Prop :=
  c + p.b0 + p.a + p.n - p.m - p.l*v.Q.val ≤ T ∧
  c + p.mp v * lg (5/2) + p.d + p.l*v.HX.val + p.t ≤ T ∧
  c + p.cells v ≤ T ∧
  c + p.n + p.k0 v ≤ T ∧
  p.cells v + p.l*v.Q.val ≤ S ∧
  p.l*v.phi + p.d + p.k0 v ≤ S ∧
  p.mp v * lg 3 ≤ S ∧
  p.n + p.k0 v ≤ S

/-- The first two bounds govern the address length. The next seven
are work estimates. The last four bound peak storage. -/
def Rates (v : Recipe) (u w : ℕ) (T S : ℝ) : Prop :=
  p.t ≤ p.a ∧ p.t ≤ p.K v ∧
  p.task v + p.b0 + p.l*v.phi + p.d + p.K v +
    max 0 (p.a-p.t-p.l*v.W) ≤ T ∧
  p.splitCost v + p.m0 + p.l*v.M1.val + p.s0 + p.t ≤ T ∧
  p.splitCost v + p.ell u w + p.l*(v.HZ.val-v.r) + p.s0 + p.K v + p.t ≤ T ∧
  p.task v + p.b0 + p.a + p.n - p.m ≤ T ∧
  p.splitCost v + p.mp v * lg (5/2) + p.d + p.l*v.HX.val + p.t ≤ T ∧
  p.splitCost v + p.cells v ≤ T ∧
  p.splitCost v + p.n + p.k0 v ≤ T ∧
  p.cells v + p.l*v.Q.val ≤ S ∧
  p.l*v.phi + p.d + p.k0 v ≤ S ∧
  p.mp v * lg 3 ≤ S ∧
  p.n + p.k0 v ≤ S

theorem split_eq (v : Recipe) :
    p.splitCost v = p.hp v - p.hg - p.hy + p.l * -(v.HZ.val + v.HX.val) := by
  unfold splitCost task Recipe.Q
  rw [Formula.val_sub,Formula.val_sub]
  ring

theorem groupG (r : Ray) : (ofRay r).hg = (ofRay r).b0 + (ofRay r).ac := by
  unfold hg b0 ac a ofRay
  exact H_AC (by positivity) (by positivity) (by positivity)

theorem groupY (r : Ray) : (ofRay r).hy = (ofRay r).s0 + (ofRay r).xy := by
  unfold hy s0 xy ofRay
  exact H_XY (by positivity) (by positivity) (by positivity)

theorem outer_cover (v : Recipe) (r : Ray) (he : r .eta = 0) (hl : r .lam = 0) :
    let p := ofRay r
    p.splitCost v = H p.m p.d 0 - H p.A p.x 0 - H p.B p.y 0 - H p.C p.z 0 := by
  simp only [split_eq,hp,hg,hy,m,d,p1,p2,p3,ofRay,he,hl,Nat.cast_zero,
    mul_zero,zero_mul,add_zero]
  exact H_cover (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)

theorem from_common {v : Recipe} {T S : ℝ} {u w : ℕ}
    (h₁ : p.t ≤ p.a) (h₂ : p.t ≤ p.K v)
    (h₃ : p.task v + p.b0 + p.l*v.phi + p.d + p.K v + max 0 (p.a-p.t-p.l*v.W) ≤ T)
    (h₄ : p.splitCost v + p.m0 + p.l*v.M1.val + p.s0 + p.t ≤ T)
    (h₅ : p.splitCost v + p.ell u w + p.l*(v.HZ.val-v.r) + p.s0 + p.K v + p.t ≤ T)
    (h : p.Common v (p.splitCost v) T S) : p.Rates v u w T S := by
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,h.2⟩
  have e := h.1
  unfold splitCost at e
  linarith only [e]

end Mass
end
end MSSC.Edition2.Profile
