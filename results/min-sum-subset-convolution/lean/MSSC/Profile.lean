import MSSC.Powers

/-! The padded profile and the rank-theoretic input are separate from the
RAM time bound. All four log sizes below are integer bit counts. -/
namespace MSSC.Profile
open MSSC.Tensor

def scale : Nat := 10^15
def leftBits : Nat := 723085349 * 10^6
def rightBits : Nat := 520818327 * 10^6
def outputBits : Nat := 849527591 * 10^6
def budgetBits : Nat := 853480540 * 10^6

/-- Ordered acute triangle with circumdiameter strictly below p.
All differences are positive under the displayed triangle inequalities. -/
def Disk (u v w p : Nat) : Prop :=
  0 < v ∧ v < u ∧ u < w ∧ w < u + v ∧ w^2 < u^2 + v^2 ∧
    (2 * u * v * w)^2 < p^2 * ((w+u)^2 - v^2) * (v^2 - (w-u)^2)

theorem diskChecked : Disk leftBits rightBits outputBits budgetBits := by
  unfold Disk leftBits rightBits outputBits budgetBits
  decide +kernel

theorem budgetChecked : budgetBits * 100000000 = 85348054 * scale := by
  decide +kernel

variable {X Y Z : Type} (T : X → Y → Z → Int)

/-- This is an external hypothesis for a fixed tensor whose dimensions
fit the padded profile. The Lean file neither asserts it for arbitrary
tensors nor postulates it for the mixed operator. -/
def RankInput : Prop :=
  ∀ p : Nat, Disk leftBits rightBits outputBits p →
    ∃ m₀ : Nat, ∀ k : Nat, m₀ ≤ k →
      ∃ A : List (Term X Y Z k), Represents T A ∧ A.length ≤ (2 ^ p) ^ k

def shortPlan (first : List (Term X Y Z 1)) (m : Nat) : List (Term X Y Z m) :=
  transport (Nat.one_mul m) (blocks first m)

theorem shortPlan_correct {first : List (Term X Y Z 1)} (h : Represents T first)
    (m : Nat) : Represents T (shortPlan first m) := by
  have move {a b : Nat} (eq : a = b) (A : List (Term X Y Z a))
      (ha : Represents T A) : Represents T (transport eq A) := by
    cases eq
    exact ha
  exact move (Nat.one_mul m) _ (blocks_correct h m)

def Uniform (first : List (Term X Y Z 1)) (p : Nat) : Prop :=
    ∃ (k : Nat) (hk : 0 < k) (A : List (Term X Y Z k)),
      Represents T A ∧ A.length ≤ (2 ^ p) ^ k ∧
      ∀ m : Nat, let D := fun r : Fin k => shortPlan first r.val
                 Represents T (assemble hk A D m) ∧
                 (assemble hk A D m).length ≤ remainderCap D * (2 ^ p) ^ m

theorem atBudget {first : List (Term X Y Z 1)} (h : Represents T first)
    (rank : RankInput T) (p : Nat) (disk : Disk leftBits rightBits outputBits p) :
    Uniform T first p := by
  obtain ⟨m₀, good⟩ := rank p disk
  obtain ⟨A, ha, small⟩ := good (m₀+1) (Nat.le_succ _)
  refine ⟨m₀+1, Nat.zero_lt_succ _, A, ha, small, ?_⟩
  intro m
  exact allPowersWithCap (B := 2^p) (D := fun r : Fin (m₀+1) => shortPlan first r.val)
    (Nat.zero_lt_succ m₀) (Nat.pow_pos (by decide : 0 < 2))
    ha (fun r => shortPlan_correct T h r.val) small m

/-- A single finite block works at every power. No numerical onset or
efficient way of finding the block follows from this implication. -/
theorem uniformBlock {first : List (Term X Y Z 1)} (h : Represents T first)
    (rank : RankInput T) : Uniform T first budgetBits :=
  atBudget T h rank budgetBits diskChecked

end MSSC.Profile
