import DualColoring.UniformBase

/-!
# Inversion by binary powering

In a field of order q = 2^b, the nonzero elements are permuted by
multiplication by a nonzero scalar. Cancellation of their product gives
the exponent q−1. A chain of b−1 squarings and multiplications followed
by one last squaring evaluates the inverse on encoded scalars.
-/

namespace DualColoring.Uniform
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring Binary RAM RAM.Word

section
variable {F : Type} [Field F]

private theorem cancel_left {a x y : F} (ha : a ≠ 0) (eq : a*x = a*y) : x = y := by
  have h := congrArg (a⁻¹ * ·) eq
  simpa only [← mul_assoc, Field.inv_mul_cancel ha, one_mul] using h

private theorem mul_nonzero {a x : F} (ha : a ≠ 0) (hx : x ≠ 0) : a*x ≠ 0 := by
  intro h
  exact hx (cancel_left ha (h.trans (mul_zero a).symm))

private theorem product_nonzero (xs : List F) (h : 0 ∉ xs) :
    xs.foldr (· * ·) 1 ≠ 0 := by
  induction xs with
  | nil => exact Ne.symm Field.zero_ne_one
  | cons x xs ih =>
    have hx : x ≠ 0 := by intro e; simp [e] at h
    exact mul_nonzero hx (ih (fun e => h (List.mem_cons_of_mem _ e)))

private theorem scale_product (a : F) (xs : List F) :
    (xs.map (a * ·)).foldr (· * ·) 1 = a^xs.length * xs.foldr (· * ·) 1 := by
  induction xs with
  | nil => simp only [List.map_nil, List.foldr_nil, List.length_nil, pow_zero, one_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons, pow_succ, ih]
    grind

end

private theorem scaled_perm (S : Supply) (a : S.carrier) (ha : a ≠ 0) :
    let l := S.values.erase 0
    (l.map (a * ·)).Perm l := by
  let l := S.values.erase 0
  have hd : l.Nodup := S.distinct.erase _
  have hz : 0 ∉ l := S.distinct.not_mem_erase
  have hm : (l.map (a * ·)).Nodup :=
    hd.map _ (fun _ _ ne e => ne (cancel_left ha e))
  have mem (x : S.carrier) : x ∈ l ↔ x ≠ 0 := by
    constructor
    · intro h e
      exact hz (e ▸ h)
    · intro h
      exact (List.mem_erase_of_ne h).mpr (S.complete x)
  apply List.perm_iff_count.mpr
  intro x
  have eq : x ∈ l.map (a * ·) ↔ x ∈ l := by
    constructor
    · intro h
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
      rw [← eq]
      exact (mem _).mpr (mul_nonzero ha ((mem _).mp hu))
    · intro h
      have back : a * (a⁻¹ * x) = x := by rw [← mul_assoc, Field.mul_inv_cancel ha, one_mul]
      refine List.mem_map.mpr ⟨a⁻¹*x,(mem _).mpr ?_,back⟩
      intro e
      rw [e, mul_zero] at back
      exact (mem _).mp h back.symm
  change List.count x (l.map (a * ·)) = List.count x l
  simp only [hm.count, hd.count, eq]

theorem supply_pow (S : Supply) (a : S.carrier) (ha : a ≠ 0) :
    a^(S.values.length - 1) = 1 := by
  let l := S.values.erase 0
  have h := (scaled_perm S a ha).foldr_eq' (f := (· * ·))
    (fun x _ y _ z => by grind) 1
  change (l.map (a * ·)).foldr (· * ·) 1 = l.foldr (· * ·) 1 at h
  rw [scale_product] at h
  have hl : l.length = S.values.length - 1 := List.length_erase_of_mem (S.complete 0)
  rw [← hl]
  apply cancel_left (product_nonzero l S.distinct.not_mem_erase)
  rw [mul_one, mul_comm, h]

private theorem supply_large (S : Supply) : 2 ≤ S.values.length := by
  have one : (1 : S.carrier) ∈ S.values.erase 0 :=
    (List.mem_erase_of_ne (Ne.symm Field.zero_ne_one)).mpr (S.complete 1)
  have h := List.length_pos_of_mem one
  rw [List.length_erase_of_mem (S.complete 0)] at h
  omega

/-- The exponent after b steps is 2^b−1. Each step charges two scalar
multiplications and six loop operations. -/
def chain (T : Ops) (z1 a : Nat) : Nat → Work Nat
  | 0 => tick 4 z1
  | b+1 =>
    let p := chain T z1 a b
    ⟨alu T true (alu T true p.val p.val) a, p.cost + 26⟩

private theorem chain_cost (T : Ops) (z1 a b : Nat) :
    (chain T z1 a b).cost = 4 + 26*b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [chain, ih, Nat.mul_succ, Nat.add_assoc]

private theorem chain_eq (S : Supply) (a : S.carrier) (b : Nat) :
    (chain (ops S) (enc S 1) (enc S a) b).val = enc S (a^(2^b - 1)) := by
  induction b with
  | zero =>
    change enc S 1 = enc S (a^0)
    rw [pow_zero]
  | succ b ih =>
    have h : 2^(b+1) - 1 = (2^b - 1) + (2^b - 1) + 1 := by
      rw [Nat.pow_succ]
      have := Nat.one_le_pow b 2 (by decide)
      omega
    simp only [chain, ih, alu_enc, ↓reduceIte, h, pow_succ a, pow_add a]

/-- Invert an encoded scalar. The six steps per bit cover computing the
bit index by shifts. The fixed charge includes the final squaring and
the branch for zero. Sizes below two are unreachable for a supply. -/
def invert (T : Ops) (z0 z1 a : Nat) : Work Nat :=
  if T.q < 2 then tick 4 z0 else
    let b := Nat.log2 T.q
    let p := chain T z1 a (b-1)
    ⟨if a = z0 then z0 else alu T true p.val p.val, p.cost + 22 + 6*b⟩

private theorem log_pos {q : Nat} (h : 2 ≤ q) : 1 ≤ Nat.log2 q :=
  (Nat.le_log2 (by omega)).mpr h

private theorem twice_le_pow (b : Nat) : 2*b ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Nat.pow_succ]
    have h := Nat.one_le_pow b 2 (by decide)
    by_cases e : b = 0
    · subst b; decide
    · omega

theorem invert_cost_log (T : Ops) (z0 z1 a : Nat) :
    (invert T z0 z1 a).cost = if T.q < 2 then 4 else 32*T.q.log2 := by
  by_cases lt : T.q < 2
  · simp [invert, lt]
  · have := log_pos (Nat.le_of_not_gt lt)
    simp only [invert, if_neg lt, chain_cost]
    omega

theorem invert_cost (T : Ops) (z0 z1 a : Nat) :
    (invert T z0 z1 a).cost ≤ 4 + 16*T.q := by
  rw [invert_cost_log]
  split
  · omega
  · have h := Nat.le_trans (twice_le_pow T.q.log2)
      (Nat.log2_self_le (n := T.q) (by omega))
    omega

private theorem scalar_inverse (S : Supply) (a : S.carrier) (ha : a ≠ 0) :
    let t := 2^(S.values.length.log2 - 1) - 1
    a^t * a^t = a⁻¹ := by
  let b := S.values.length.log2
  have hb : 1 ≤ b := log_pos (supply_large S)
  have q : S.values.length = 2^b := by
    unfold b
    rw [S.order, Nat.log2_two_pow]
  let t := 2^(b-1) - 1
  have exp : t+t+1 = S.values.length - 1 := by
    unfold t
    have h : 2^(b-1) * 2 = S.values.length := by
      rw [← Nat.pow_succ, show (b-1).succ = b by omega, ← q]
    have := Nat.one_le_pow (b-1) 2 (by decide)
    omega
  change a^t * a^t = a⁻¹
  apply cancel_left ha
  rw [Field.mul_inv_cancel ha, mul_comm a, ← pow_add a, ← pow_succ a,
    exp, supply_pow S a ha]

theorem invert_eq (S : Supply) (a : S.carrier) :
    (invert (ops S) (enc S 0) (enc S 1) (enc S a)).val = enc S a⁻¹ := by
  have h : ¬ (ops S).q < 2 := Nat.not_lt_of_ge (supply_large S)
  rw [invert, if_neg h]
  by_cases hz : a = 0
  · subst a
    simp only [↓reduceIte, Field.inv_zero]
  · have ne : enc S a ≠ enc S 0 := fun e => hz (enc_injective S e)
    simp only [if_neg ne, chain_eq, alu_enc, ↓reduceIte, show (ops S).q = S.values.length from rfl,
      scalar_inverse S a hz]

end DualColoring.Uniform
