import HeapBounds.Resampling

/-! Indicator tests suffice for the fifteen-label balance identity.
All the input equalities below are equalities of integers. The test
weight has denominator 60, accounting for the two child orientations
and the fifteen positions of the free key. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open Finset
open scoped Classical
noncomputable section

abbrev View := Marks × Marks × Path

def markOf (x : Bool × Bool × Bool) : Marks := ⟨x.1,x.2.1,x.2.2⟩
def riseOf : Bool × Bool → Rise
  | (false,false) => .seven
  | (false,true) => .three
  | (true,false) => .leaf
  | (true,true) => .none

local instance : Fintype Marks :=
  Fintype.ofSurjective markOf (by rintro ⟨a,b,c⟩; exact ⟨(a,b,c),rfl⟩)

local instance : Fintype Path :=
  Fintype.ofSurjective (fun x : Bool × Bool × Bool × Bool =>
    (⟨x.1,x.2.1,riseOf x.2.2⟩ : Path)) (by
    rintro ⟨a,b,c⟩
    cases c
    · exact ⟨(a,b,false,false),rfl⟩
    · exact ⟨(a,b,false,true),rfl⟩
    · exact ⟨(a,b,true,false),rfl⟩
    · exact ⟨(a,b,true,true),rfl⟩)

def view (q : Ranks 15) : View :=
  let a := localBlock q left7
  let b := localBlock q right7
  (marks a,marks b,observe (q 0).val a b)

def hitView (v : View) (a b : Marks) (p : Path) : ℕ :=
  if (a,b,p) = v then 1 else 0

def probe (v : View) : Test := fun a b p => (hitView v a b p : ℝ)

def ways (f : Rise → ℕ) : ℕ :=
  f .seven + 2*f .three + 4*f .leaf + 8*f .none

def chooseSide (m : Marks) (f : Bool → ℕ) : ℕ :=
  if m.directed then 2 * f true else f true + f false

def expected (v : View) (a b : Marks) : ℕ :=
  chooseSide a (fun i => ways (fun e => hitView v a b ⟨true,i,e⟩)) +
  chooseSide b (fun i => ways (fun e => hitView v a b ⟨false,i,e⟩))

def Counts : Prop :=
  ∀ v : View, 60 * (∑ q, if view q = v then 1 else 0 : ℕ) =
    ∑ q, expected v (view q).1 (view q).2.1

theorem expected_eq (v : View) (a b : Marks) (p : Path) :
    (expected v a b : ℝ) = 60 * resample (probe v) a b p := by
  simp only [expected,resample,probe,chooseSide,trial,direction,ways,climb_law]
  split_ifs <;> push_cast <;> ring

theorem probe_balance (h : Counts) (v : View) :
    ∑ q, localTest (probe v) q = ∑ q, localTest (resample (probe v)) q := by
  have hv := congrArg (fun x : ℕ => (x : ℝ)) (h v)
  simp only [Nat.cast_mul,Nat.cast_sum] at hv
  have he (q : Ranks 15) : (expected v (view q).1 (view q).2.1 : ℝ) =
      60 * localTest (resample (probe v)) q :=
    expected_eq v (view q).1 (view q).2.1 (view q).2.2
  simp_rw [he] at hv
  rw [← Finset.mul_sum] at hv
  norm_num only [Nat.cast_ofNat] at hv
  exact mul_left_cancel₀ (by norm_num : (60:ℝ) ≠ 0) hv

theorem probes (f : Test) (a b : Marks) (p : Path) :
    ∑ v : View, probe v a b p * f v.1 v.2.1 v.2.2 = f a b p := by
  simp [probe,hitView]

theorem resampled_probes (f : Test) (a b : Marks) (p : Path) :
    ∑ v : View, resample (probe v) a b p * f v.1 v.2.1 v.2.2 = resample f a b p := by
  have sd (g : View → ℝ) (d : ℝ) : (∑ v, g v / d) = (∑ v, g v) / d := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  simp only [resample,trial,direction,climb_law]
  split_ifs <;>
    simp only [div_mul_eq_mul_div,add_mul,mul_assoc,sum_add_distrib,sd,
      ← Finset.mul_sum,probes]

theorem balance_of_counts (h : Counts) : Balance := by
  intro f
  have eq (v : View) := congrArg (fun x : ℝ => x * f v.1 v.2.1 v.2.2) (probe_balance h v)
  have z := sum_congr (s₁ := univ) rfl (fun v _ => eq v)
  simp only [sum_mul] at z
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Ranks 15)))
    (f := fun v q => localTest (resample (probe v)) q * f v.1 v.2.1 v.2.2)] at z
  simpa only [localTest,probes,resampled_probes] using z

theorem fresh_of_counts (h : Counts) : Fresh rows :=
  fresh_of_balance (balance_of_counts h)

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.fresh_of_counts
