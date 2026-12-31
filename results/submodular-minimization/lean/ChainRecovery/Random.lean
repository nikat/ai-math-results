module

public import ChainRecovery.Transcripts

/-!
# Randomness and finite averaging
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

/-- The four properties of expectation used in the lower bounds.
Finite and arbitrary random seeds are both allowed. Only integrable
observables enter any expectation identity. -/
structure Law (Ω : Type) where
  E : (Ω → ℝ) → ℝ
  integrable : (Ω → ℝ) → Prop
  const : ∀ c, integrable (fun _ => c) ∧ E (fun _ => c) = c
  add : ∀ f g, integrable f → integrable g →
    integrable (fun ω => f ω + g ω) ∧ E (fun ω => f ω + g ω) = E f + E g
  mono : ∀ f g, integrable f → integrable g → (∀ ω, f ω ≤ g ω) → E f ≤ E g

variable {Ω α ι : Type}

namespace Law

def point (ω : Ω) : Law Ω where
  E f := f ω
  integrable _ := True
  const _ := ⟨trivial,rfl⟩
  add _ _ _ _ := ⟨trivial,rfl⟩
  mono _ _ _ _ h := h _

def mixture (D : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ ω ∈ D, 0 ≤ p ω) (hD : ∑ ω ∈ D, p ω = 1) : Law Ω where
  E f := ∑ ω ∈ D, p ω * f ω
  integrable _ := True
  const c := by simp [← sum_mul,hD]
  add f g _ _ := by simp [mul_add, sum_add_distrib]
  mono f g _ _ h := sum_le_sum (fun ω hm => mul_le_mul_of_nonneg_left (h ω) (hp ω hm))

variable (P : Law Ω)

theorem sum (A : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ A, P.integrable (f i)) :
    P.integrable (fun ω => ∑ i ∈ A, f i ω) ∧
    P.E (fun ω => ∑ i ∈ A, f i ω) = ∑ i ∈ A, P.E (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using P.const 0
  | @insert a A ha ih =>
    obtain ⟨hi,he⟩ := ih (fun i hm => hf i (mem_insert_of_mem hm))
    have h := P.add _ _ (hf a (mem_insert_self _ _)) hi
    simpa only [sum_insert ha,he] using h

theorem average (A : Finset ι) (f : ι → Ω → ℝ) (g : Ω → ℝ) (s : ℝ)
    (hf : ∀ i ∈ A, P.integrable (f i) ∧ s ≤ P.E (f i))
    (hg : P.integrable g) (h : ∀ ω, (∑ i ∈ A, f i ω) ≤ g ω) :
    s * A.card ≤ P.E g := by
  obtain ⟨hi,he⟩ := P.sum A f (fun i hm => (hf i hm).1)
  refine le_trans ?_ (P.mono _ _ hi hg h)
  rw [he]
  simpa [mul_comm] using sum_le_sum (fun i hm => (hf i hm).2)

end Law

open scoped Classical

def byBudget (read : α → Row n → Prop) (T : Ω → Tree n α) (q : ℕ) (f : Table n)
    (ω : Ω) : ℝ :=
  if Exact read (T ω) f ∧ (T ω).cost f ≤ q then 1 else 0

/-- A particularly small promised class suffices for the lower bounds. -/
def Ternary (f : Table n) : Prop :=
  Legal f ∧ f ∅ = 0 ∧ ∀ S, f S = 0 ∨ f S = 1 ∨ f S = 2

theorem Hard.ternary {M : Hard.Placement n} (h : Hard.Matching (Hard.bottom n) M) :
    Ternary (Hard.table (Hard.bottom n) M) := by
  refine ⟨Hard.legal h,?_,?_⟩
  · simp [Hard.table,Hard.score_zero (.inl (empty_subset (Hard.bottom n)))]
  intro S
  have hle : Hard.score (Hard.bottom n) M S ≤ 2 :=
    (Hard.score_le _ _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  unfold Hard.table
  exact_mod_cast (by omega : Hard.score (Hard.bottom n) M S = 0 ∨
    Hard.score (Hard.bottom n) M S = 1 ∨ Hard.score (Hard.bottom n) M S = 2)

/-- Each ternary input separately must be decoded correctly within q queries with
probability at least s. There is no cost restriction on unsuccessful runs. -/
def Reliable (P : Law Ω) (read : α → Row n → Prop) (T : Ω → Tree n α)
    (q : ℕ) (s : ℝ) : Prop :=
  ∀ f : Table n, Ternary f →
    P.integrable (byBudget read T q f) ∧ s ≤ P.E (byBudget read T q f)

namespace Hard

variable {P : Law Ω} {read : α → Row n → Prop} {T : Ω → Tree n α}
    {q : ℕ} {s : ℝ}

theorem successes (read : α → Row n → Prop) (T : Ω → Tree n α) (q t : ℕ) (ω : Ω) :
    ∑ M ∈ family (bottom n) t, byBudget read T q (table (bottom n) M) ω ≤
      (words q t : ℝ) := by
  rw [show (∑ M ∈ family (bottom n) t, byBudget read T q (table (bottom n) M) ω) =
    (((family (bottom n) t).filter fun M =>
      Exact read (T ω) (table (bottom n) M) ∧ (T ω).cost (table (bottom n) M) ≤ q).card : ℝ)
    from sum_boole _ _]
  apply Nat.cast_le.mpr
  refine transcripts read (T ω) (bottom n) _ ∅ q t ?_
  intro M h
  obtain ⟨hM,ho,hq⟩ := mem_filter.mp h
  obtain ⟨hM,hc⟩ := mem_family.mp hM
  exact ⟨hM,empty_subset _,by simp [hc],ho,hq⟩

theorem finite_lower (h : Reliable P read T q s) (t : ℕ) :
    s * (family (bottom n) t).card ≤ ∑ r ∈ range (t+1), (q.choose r : ℝ) := by
  have hh := P.average (family (bottom n) t)
    (fun M => byBudget read T q (table (bottom n) M)) _ s
    (fun M hm => h _ (ternary (mem_family.mp hm).1)) (P.const (words q t)).1
    (successes read T q t)
  rw [(P.const (words q t)).2,words_sum,Nat.cast_sum] at hh
  exact hh

theorem finite_power (h : Reliable P read T q s) (hs : 0 ≤ s) (t : ℕ) :
    s * (((n - n/2 + 1 - t : ℕ):ℝ) * ((n/2 + 1 - t : ℕ):ℝ))^t ≤
    ((q:ℝ) + t)^t := by
  have hh := finite_lower h t
  rw [← Nat.cast_sum, ← words_sum] at hh
  have hq := hh.trans (Nat.cast_le.mpr (words_choose q t))
  have hm := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg t.factorial)
  rw [mul_assoc,← Nat.cast_mul,family_count,bottom_card,
    mul_comm _ (t.factorial : ℝ), ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose] at hm
  rw [← Nat.cast_add, ← Nat.cast_pow]
  refine le_trans ?_ (hm.trans (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ hs
  exact_mod_cast Nat.mul_le_mul (Nat.pow_sub_le_descFactorial (n-n/2) t)
    (Nat.pow_sub_le_descFactorial (n/2) t)

end Hard

end ChainRecovery
