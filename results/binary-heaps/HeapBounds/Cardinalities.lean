import HeapBounds.Grouped

/-! The expected side of the finite comparison is forced by the actual
counts. Only one set of cardinalities on the fifteen-key orders is needed. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven.Path Finset
open scoped Classical
attribute [local instance] instFintypePath
noncomputable section

def population (a b : Marks) :=
  n table (encodeFlags a) * n table (encodeFlags b) * 2 * 1716 * 15

def unitWeight (a b : Marks) (p : Path) :=
  dir (if p.left then encodeFlags a else encodeFlags b) p.first * 2^encodeRise p.rise

theorem dir_flags (a : Marks) (s : Bool) :
    dir (encodeFlags a) s = if a.directed then (if s then 2 else 0) else 1 := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases s <;> decide

theorem weight_eq (a b : Marks) (p : Path) :
    expected (a,b,p) a b = unitWeight a b p := by
  rcases p with ⟨l,f,e⟩
  cases l <;> cases f <;> cases e <;>
    simp [unitWeight,dir_flags,expected,chooseSide,ways,hitView,encodeRise]

theorem total_weight (a b : Marks) : ∑ p, unitWeight a b p = 60 := by
  simp_rw [← weight_eq]
  simp only [expected, chooseSide, ways]
  split_ifs <;> simp [hitView,sum_add_distrib,← mul_sum]

theorem single (a b c d : Marks) (p : Path) :
    expected (a,b,p) c d =
      (if c = a ∧ d = b then 1 else 0) * unitWeight a b p := by
  by_cases h : c = a
  · subst c
    by_cases u : d = b
    · subst d
      simp [weight_eq]
    · simp [expected,chooseSide,ways,hitView,u]
  · simp [expected,chooseSide,ways,hitView,h]

def Cardinalities : Prop :=
  ∀ v : View, (∑ q, if view q = v then 1 else 0 : ℕ) =
    observed table (encodeFlags v.1) (encodeFlags v.2.1)
      v.2.2.left v.2.2.first (encodeRise v.2.2.rise)

theorem recover (h : Cardinalities) (a b : Marks) :
    (∑ q, if (view q).1 = a ∧ (view q).2.1 = b then 1 else 0 : ℕ) =
      population a b := by
  have row (p : Path) : 60 * (∑ q, if view q = (a,b,p) then 1 else 0 : ℕ) =
      population a b * unitWeight a b p := by
    rw [h (a,b,p), checked (flag_bound _) (flag_bound _) _ _ (by cases p.rise <;> decide)]
    simp only [population,unitWeight,predicted,mul_assoc]
  have eq := sum_congr (s₁ := univ) rfl (fun p _ => row p)
  rw [← mul_sum,← mul_sum,total_weight,sum_comm,mul_comm (population a b)] at eq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 60 by decide)
  have eq' (v : View) :
      (∑ p : Path, if v = (a,b,p) then 1 else 0 : ℕ) =
      (if v.1 = a ∧ v.2.1 = b then 1 else 0) := by
    rcases v with ⟨c,d,p⟩
    by_cases h₁ : c = a <;> by_cases h₂ : d = b <;> simp [h₁,h₂]
  simpa only [eq'] using eq

theorem grouping_of_cardinalities (h : Cardinalities) : Grouping := by
  refine ⟨h,?_⟩
  rintro ⟨a,b,p⟩
  simp only [single,← sum_mul,recover h,population,unitWeight,predicted,mul_assoc]

theorem fresh_of_cardinalities (h : Cardinalities) : Fresh rows :=
  fresh_of_counts (grouping_of_cardinalities h).counts

def readyOfCardinalities (h : Cardinalities) : Ready :=
  completeReady (fresh_of_cardinalities h)

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.grouping_of_cardinalities
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.readyOfCardinalities
