import MSSC.ProfileRateReference

/-! Exact agreement with the rounded counts and the nontruncating
subtractions of the register program. N denotes a multiplier of the
local table scale. -/

namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design} {i l j N : ℕ} {p : Mass}

def discrete (D : Design) (N i l j : ℕ) : Mass :=
  ⟨zoneI D N i l j, zoneJ D N i l j, zoneL D N i l j,
    roundedCount D Point.x i l j, roundedCount D Point.y i l j,
    roundedCount D Point.z i l j, width D i l j,
    ↑(copies D N i l j * N), roundedCount D Point.eta i l j, ↑(i+l+j)⟩

theorem discrete_nn (D : Design) (N i l j : ℕ) : Nonnegative (discrete D N i l j) := by
  constructor <;> simp only [discrete] <;> positivity

theorem scale_pos : 0 < scale := by decide

theorem floor_pair (a b : ℕ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < (↑(a/b):ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have hi : a < (a/b+1)*b := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/b)]
    have := Nat.div_add_mod a b
    have h := Nat.mod_lt a hb
    omega
  exact_mod_cast hi

theorem quota_floor (D : Design) (f : Point → ℕ) (hn : 0 < i+l+j) :
    (roundedCount D f i l j:ℝ) ≤ quota D f i l j ∧
      quota D f i l j < (roundedCount D f i l j:ℝ)+1 :=
  floor_pair _ _ (divisor_pos hn)

theorem copies_exact (hr : Reference D i l j p) (hn : 0 < i+l+j) (N : ℕ) :
    copies D N i l j = roundedCount D Point.lam i l j / (N*scale) := by
  have e : (roundedCount D Point.lam i l j:ℝ) ≤ (↑(i+l+j):ℝ) :=
    (quota_floor D Point.lam hn).1.trans
      (hr.lf ▸ (hr.limit.trans_eq hr.input))
  have b : roundedCount D Point.lam i l j ≤ i+l+j := by exact_mod_cast e
  exact min_eq_right ((Nat.div_le_self _ _).trans b)

theorem copies_floor (hr : Reference D i l j p) (hn : 0 < i+l+j) (hn' : 0 < N) :
    (discrete D N i l j).l ≤ p.l ∧ p.l < (discrete D N i l j).l+N := by
  let e := (i+l+j)*(numer D i l j).lam
  let b := divisor i l j
  have hp : 0 < b := divisor_pos hn
  have hs : 0 < scale := scale_pos
  have f := floor_pair e (b*(N*scale)) (by positivity)
  rw [← Nat.div_div_eq_div_mul] at f
  have eq : p.l = ((e:ℝ)/((b*(N*scale):ℕ):ℝ))*N := by
    have h : p.l * ↑scale = (e:ℝ)/b := hr.lf
    push_cast
    field_simp
    field_simp at h
    linarith only [h]
  change ↑(copies D N i l j * N) ≤ p.l ∧ p.l < (↑(copies D N i l j * N):ℝ) + N
  rw [copies_exact hr hn, Nat.cast_mul, eq]
  refine ⟨mul_le_mul_of_nonneg_right f.1 (by positivity),?_⟩
  have a := mul_lt_mul_of_pos_right f.2 (by positivity : (0:ℝ) < N)
  rw [add_mul,one_mul] at a
  exact a

structure Rounding (p q : Mass) (N : ℕ) : Prop where
  x : q.x ≤ p.x ∧ p.x < q.x+1
  y : q.y ≤ p.y ∧ p.y < q.y+1
  z : q.z ≤ p.z ∧ p.z < q.z+1
  f : q.f ≤ p.f ∧ p.f < q.f+1
  t : q.t ≤ p.t ∧ p.t < q.t+1
  l : q.l ≤ p.l ∧ p.l < q.l+N
  n : q.n = p.n

theorem width_exact (hr : Reference D i l j p) (hn : 0 < i+l+j) :
    width D i l j = roundedCount D Point.t i l j := by
  have ht := (quota_floor D Point.t hn).1
  rw [← hr.tf] at ht
  have h := ht.trans hr.prices.1
  have h1 := hr.one
  have h3 := hr.three
  unfold Mass.p1 at h1
  unfold Mass.p3 at h3
  unfold Mass.a at h
  have hp := hr.ln
  have bd : (roundedCount D Point.t i l j : ℝ) ≤ (↑(i+l+j):ℝ) := by
    push_cast
    linarith only [h1,h3,h,hr.x,hr.z,hr.f,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (recipe D).h1) hp,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (recipe D).z3) hp,Nat.cast_nonneg (α:=ℝ) l]
  exact min_eq_right (by exact_mod_cast bd)

theorem rounding (hr : Reference D i l j p) (hn : 0 < i+l+j) (hn' : 0 < N) :
    Rounding p (discrete D N i l j) N := by
  refine ⟨?_,?_,?_,?_,?_,copies_floor hr hn hn',hr.input.symm⟩
  · rw [hr.xf]; exact quota_floor _ _ hn
  · rw [hr.yf]; exact quota_floor _ _ hn
  · rw [hr.zf]; exact quota_floor _ _ hn
  · rw [hr.ff]; exact quota_floor _ _ hn
  · rw [hr.tf]
    simp only [discrete,width_exact hr hn]
    exact quota_floor _ _ hn

/-- The three natural subtractions in the register program preserve
the entire input. No part is silently truncated. -/
structure Partition (d : Recipe) (q : Mass) (i l j : ℕ) : Prop where
  one : q.p1 d = i
  two : q.p2 d = j
  three : q.p3 d = l
  size : q.n = ((i+l+j:ℕ):ℝ)

private theorem restore {n a b c d : ℕ} (e : (a:ℝ)+b+c*d ≤ n) :
    ((↑(n-a-b-c*d):ℝ)) + a + b + c*d = n := by
  have en : a+b+c*d ≤ n := by exact_mod_cast e
  have eq : (n-a-b-c*d)+a+b+c*d = n := by omega
  exact_mod_cast eq

theorem partition {N : ℕ} (hr : Reference D i l j p)
    (h : Rounding p (discrete D N i l j) N) :
    Partition (recipe D) (discrete D N i l j) i l j := by
  let q := discrete D N i l j
  let v := recipe D
  have a1 : q.f + q.x + q.l*v.h1 ≤ i := by
    have ht := hr.one
    unfold Mass.p1 at ht
    have e := mul_le_mul_of_nonneg_right h.l.1 (Nat.cast_nonneg (α:=ℝ) v.h1)
    change (discrete D N i l j).f + (discrete D N i l j).x +
      (discrete D N i l j).l*(recipe D).h1 ≤ _
    unfold v at e
    linarith only [ht,e,h.f.1,h.x.1,hr.A]
  have a2 : 0 + q.y + q.l*v.h2 ≤ j := by
    have ht := hr.two
    unfold Mass.p2 at ht
    have e := mul_le_mul_of_nonneg_right h.l.1 (Nat.cast_nonneg (α:=ℝ) v.h2)
    unfold q v
    unfold v at e
    linarith only [ht,e,h.y.1,hr.B]
  have a3 : 0 + q.z + q.l*v.z3 ≤ l := by
    have ht := hr.three
    unfold Mass.p3 at ht
    have e := mul_le_mul_of_nonneg_right h.l.1 (Nat.cast_nonneg (α:=ℝ) v.z3)
    unfold q v
    unfold v at e
    linarith only [ht,e,h.z.1,hr.C]
  simp only [q,discrete,Nat.cast_mul,mul_assoc] at a1 a2 a3
  constructor
  · have eq := restore (n:=i) (a:=roundedCount D Point.eta i l j)
      (b:=roundedCount D Point.x i l j) (c:=copies D N i l j)
      (d:=N*v.h1) (by rw [Nat.cast_mul]; exact a1)
    rw [Nat.cast_mul] at eq
    simp only [Mass.p1,discrete,zoneI,Nat.cast_mul]
    unfold v at eq
    unfold Recipe.h1 at eq ⊢
    linarith only [eq]
  · have eq := restore (n:=j) (a:=0) (b:=roundedCount D Point.y i l j)
      (c:=copies D N i l j) (d:=N*v.h2) (by rw [Nat.cast_zero,Nat.cast_mul]; exact a2)
    rw [Nat.cast_mul,Nat.sub_zero,Nat.cast_zero] at eq
    simp only [Mass.p2,discrete,zoneJ,Nat.cast_mul]
    unfold v at eq
    unfold Recipe.h2 at eq ⊢
    linarith only [eq]
  · have eq := restore (n:=l) (a:=0) (b:=roundedCount D Point.z i l j)
      (c:=copies D N i l j) (d:=N*v.z3) (by rw [Nat.cast_zero,Nat.cast_mul]; exact a3)
    rw [Nat.cast_mul,Nat.sub_zero,Nat.cast_zero] at eq
    simp only [Mass.p3,discrete,zoneL,Nat.cast_mul]
    unfold v at eq
    linarith only [eq]
  · rfl

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.partition
