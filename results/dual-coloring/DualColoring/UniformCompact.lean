import DualColoring.UniformField

/-!
# Deferring the final quadratic level

The direct arithmetic engine retains a pair of addition and multiplication
tables. A compact engine may instead retain the preceding tables and
calculate an entry of the last level on demand.
-/

attribute [local irreducible] DualColoring.Binary.sampleField

namespace DualColoring.Uniform
open Binary RAM.Word

structure Ops where
  q : Nat
  op : Bool → Nat → Nat → Nat

def alu (T : Ops) (b : Bool) (i j : Nat) := T.op b i j

def ops (S : Supply) : Ops := ⟨S.values.length, lookup (tables S)⟩

theorem alu_enc (S : Supply) (b : Bool) (x y : S.carrier) :
    alu (ops S) b (enc S x) (enc S y) = enc S (if b then x*y else x+y) :=
  lookup_enc S b x y

structure Engine where
  tab : Ops
  zero : Nat
  one : Nat

def engine (S : Supply) : Engine := ⟨ops S,enc S 0,enc S 1⟩

def direct (W : CodeField) : Engine :=
  ⟨⟨W.tab.q,lookup W.tab⟩,W.zero,W.one⟩

theorem direct_rep (S : Supply) : direct (represent S) = engine S := rfl


/-- Use the flattened address of the larger tables. The range check
matches the default-zero semantics even for arbitrary natural operands
that are outside the field encoding. -/
def deferredOp (W : CodeField) (b : Bool) (i j : Nat) : Nat :=
  let r := W.tab.q * W.tab.q
  let k := address r i j
  if k < r*r then
    let pair := entry W k
    if b then pair.2 else pair.1
  else 0

def deferred (W : CodeField) : Engine :=
  let q := W.tab.q
  ⟨⟨q*q,deferredOp W⟩,address q W.zero W.zero,address q W.one W.zero⟩

theorem deferred_lookup (W : CodeField) :
    deferredOp W = lookup (grow W).1.tab := by
  funext b i j
  cases b <;>
    simp only [deferredOp,lookup,table,grow,fill_eq,Array.getElem?_ofFn,
      Bool.false_eq_true,↓reduceIte] <;> split <;> rfl

theorem deferred_grow (W : CodeField) :
    deferred W = direct (grow W).1 := by
  unfold deferred
  rw [deferred_lookup]
  rfl

/-- Eight control steps per iteration cover the fuel test, order
comparisons, calculation of the next order, and the loop transition.
At the final extension, construct only the new descriptors. -/
def compactClimb (target : Nat) : Nat → CodeField → Engine × Nat
  | 0,W => (direct W,8)
  | k+1,W =>
    if W.tab.q < target then
      if k = 0 ∨ target ≤ W.tab.q * W.tab.q then
        (deferred W,32)
      else
        let next := grow W
        let last := compactClimb target k next.1
        (last.1, 8 + next.2 + last.2)
    else (direct W,8)

def compact (n : Nat) : Engine × Nat :=
  let target := (n+1) * 128
  let last := compactClimb target target seed
  (last.1, 32 + last.2)

private theorem stop (target k : Nat) (W : CodeField)
    (done : k = 0 ∨ target ≤ W.tab.q * W.tab.q) :
    climb target k (grow W).1 = ((grow W).1,8) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : target ≤ (grow W).1.tab.q := done.resolve_left (Nat.succ_ne_zero _)
    rw [climb, if_neg (Nat.not_lt_of_ge h)]

private theorem grow_cost (W : CodeField) :
    (grow W).2 = 24 + 64 * (W.tab.q * W.tab.q)^2 := by
  simp only [grow, fill_eq, Nat.pow_two]
  omega

theorem compactClimb_eq (target k : Nat) (W : CodeField) :
    (compactClimb target k W).1 = direct (climb target k W).1 := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [compactClimb,climb]
    by_cases lt : W.tab.q < target
    · rw [if_pos lt, if_pos lt]
      by_cases done : k = 0 ∨ target ≤ W.tab.q*W.tab.q
      · rw [if_pos done, deferred_grow]
        simp only [stop target k W done]
      · rw [if_neg done]
        exact ih _
    · rw [if_neg lt, if_neg lt]

theorem compactClimb_cost (target k : Nat) (W : CodeField) :
    (compactClimb target k W).2 ≤ (climb target k W).2 := by
  induction k generalizing W with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [compactClimb,climb]
    by_cases lt : W.tab.q < target
    · rw [if_pos lt, if_pos lt]
      by_cases done : k = 0 ∨ target ≤ W.tab.q*W.tab.q
      · rw [if_pos done]
        simp only [grow_cost]
        omega
      · rw [if_neg done]
        exact Nat.add_le_add_left (ih _) _
    · rw [if_neg lt, if_neg lt]; exact Nat.le_refl _

theorem compact_direct (n : Nat) : (compact n).1 = direct (generate n).1 := by
  simp only [compact,generate,compactClimb_eq]

theorem compact_eq (n : Nat) : (compact n).1 = engine (sampleField n) := by
  rw [compact_direct,generate_eq,direct_rep]

theorem compact_cost (n : Nat) : (compact n).2 ≤ (generate n).2 := by
  simp only [compact,generate]
  exact Nat.add_le_add_left (compactClimb_cost _ _ _) _

/-- Earlier levels form a geometrically increasing sequence. The last
materialized order never exceeds the target. -/
theorem compactClimb_bound (target k : Nat) (W : CodeField)
    (lo : 2 ≤ W.tab.q) (hi : W.tab.q ≤ target) :
    (compactClimb target k W).2 + 128*W.tab.q^2 ≤ 32 + 128*target^2 := by
  have sq := Nat.pow_le_pow_left hi 2
  induction k generalizing W with
  | zero =>
    simp only [compactClimb]
    omega
  | succ k ih =>
    rw [compactClimb]
    by_cases lt : W.tab.q < target
    · rw [if_pos lt]
      by_cases done : k = 0 ∨ target ≤ W.tab.q * W.tab.q
      · rw [if_pos done]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ sq) _
      · rw [if_neg done]
        have hq : (grow W).1.tab.q = W.tab.q^2 := (Nat.pow_two _).symm
        have four : 4 ≤ W.tab.q^2 := Nat.pow_le_pow_left lo 2
        have below : (grow W).1.tab.q ≤ target :=
          Nat.le_of_lt (Nat.lt_of_not_ge (fun h => done (.inr h)))
        have prior := ih (grow W).1 (by omega) below (Nat.pow_le_pow_left below 2)
        rw [hq] at prior
        have step : 4 * W.tab.q^2 ≤ (W.tab.q^2)^2 :=
          Nat.le_trans (Nat.mul_le_mul_right _ four) (Nat.le_of_eq (Nat.pow_two _).symm)
        simp only [grow_cost, ← Nat.pow_two]
        omega
    · rw [if_neg lt]
      dsimp only
      omega

private theorem compactSeed_bound (m : Nat) (lo : 2 ≤ m) :
    32 + (compactClimb m m seed).2 ≤ 128*m^2 := by
  have h := compactClimb_bound m m seed (Nat.le_refl _) lo
  rw [show seed.tab.q = 2 by rfl] at h
  omega

/-- Omitting the last materialization reduces the worst-case setup
charge to a quadratic function of the input order. -/
theorem compact_bound (n : Nat) : (compact n).2 ≤ 2^21*(n+1)^2 := by
  simp only [compact]
  refine Nat.le_trans (compactSeed_bound ((n+1)*128) (by omega)) ?_
  rw [Nat.mul_pow, Nat.mul_comm ((n+1)^2), ← Nat.mul_assoc]
  exact Nat.le_refl _

end DualColoring.Uniform
