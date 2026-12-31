import DualColoring.PowerScore
import DualColoring.Supply

/-!
# Sampling widths and the explicit field

The alphabet is a prefix of the quadratic tower. Its size is the
smallest power of two above 128 times the degree bound. The extension
degree of the ambient field need not equal the number of sampled bits.
-/

namespace DualColoring.Direct
open Binary Detection Circuit Sieve Lean.Grind

def limit (t : Nat) := (t-1)*(2*t-3)
def width (d : Nat) := (128*d).log2 + 1
def alphabet (d : Nat) := 2 ^ width d
def bitLimit (k : Nat) := k * (8 + 3 * ((k+1).log2 + 1))

theorem large (d : Nat) : 128*d < alphabet d := Nat.lt_log2_self

theorem width_le {d b : Nat} (hd : 0 < d) (h : 128*d < 2^b) : width d ≤ b :=
  (Nat.log2_lt (by omega : 128*d ≠ 0)).mpr h

theorem alphabet_high {d : Nat} (hd : 0 < d) : alphabet d ≤ 256*d := by
  have lo : 2^((128*d).log2) ≤ 128*d := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.lt_irrefl _ ((Nat.log2_lt (by omega : 128*d ≠ 0)).mpr h)
  rw [alphabet,width,Nat.pow_succ]
  omega

theorem threshold_small (t : Nat) : limit t ≤ 2*t*t := by
  have le := Nat.mul_le_mul (Nat.sub_le t 1) (Nat.sub_le (2*t) 3)
  rw [Nat.mul_comm t (2*t)] at le
  exact le

theorem kernel_width {t m k : Nat} (ht : 0<t) (b : t≤k)
    (lo : t≤m) (hi : m ≤ limit t) :
    width (t*m) ≤ 8 + 3 * ((k+1).log2 + 1) := by
  let l := (k+1).log2 + 1
  have lt : t < 2^l := Nat.lt_of_le_of_lt (by omega : t ≤ k+1) Nat.lt_log2_self
  have e : 128*(t*m) ≤ 2^8*t^3 := by
    have h := Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left t (Nat.le_trans hi (threshold_small t)))
    exact Nat.le_trans h (by grind)
  apply width_le (Nat.mul_pos ht (by omega))
  apply Nat.lt_of_le_of_lt e
  rw [Nat.pow_add,Nat.mul_comm 3, Nat.pow_mul]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by decide)

theorem kernel_bits {t m k : Nat} (ht : 0<t) (b : t≤k)
    (lo : t≤m) (hi : m ≤ limit t) :
    t * width (t*m) ≤ bitLimit k :=
  Nat.mul_le_mul b (kernel_width ht b lo hi)

theorem half_width {t : Nat} (ht : 4 ≤ t) :
    2*t-3 < 2 ^ (width (t*(t-1)) / 2) := by
  let w := width (t*(t-1))
  have h : 128*(t*(t-1)) < 2^w := large _
  have high : 2^w ≤ 2 * (2^(w/2))^2 := by
    rw [← Nat.pow_mul,← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have low : 2*(2*t-3)^2 ≤ 128*(t*(t-1)) := by
    have le := Nat.pow_le_pow_left (show 2*t-3 ≤ 2*(t-1) by omega) 2
    have le' := Nat.mul_le_mul_right (t-1) (Nat.sub_le t 1)
    rw [Nat.mul_pow,Nat.pow_two (t-1)] at le
    omega
  apply Nat.lt_of_not_ge
  intro hn
  have e : (2^(w/2))^2 ≤ (2*t-3)^2 := Nat.pow_le_pow_left hn 2
  omega

theorem exact_bits {t m : Nat} (ht : 0<t) (lo : t ≤ m) (hi : m ≤ limit t) :
    t * width (t*m) ≤ 2*(t-1)*width (t*(t-1)) := by
  by_cases small : t < 4
  · have step : t=1 ∨ t=2 ∨ t=3 := by omega
    rcases step with rfl|rfl|rfl
    · simp [limit] at hi; omega
    · simp [limit] at hi; omega
    · have e : m ≤ 6 := hi
      have h : width (3*m) ≤ 12 := width_le (by omega) (by omega)
      have old : width (3*(3-1)) = 10 := by decide
      rw [old]; omega
  let w := width (t*(t-1))
  have ht' : 4 ≤ t := by omega
  have e1 : 128*(t*(t-1)) < 2^w := large _
  have e2 : 2*t-3 < 2^(w/2) := half_width ht'
  have more : 128*(t*m) < 2^(w+w/2) := by
    have le := Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left t hi)
    rw [limit,← Nat.mul_assoc t,← Nat.mul_assoc 128 (t*(t-1))] at le
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_lt_of_lt e1 e2)
  have e := width_le (Nat.mul_pos ht (by omega)) more
  have a := Nat.mul_le_mul_left t e
  have b := Nat.mul_le_mul_left t (show w/2 * 2 ≤ w by omega)
  have c := Nat.mul_le_mul_right w ht'
  have z := Nat.mul_sub_right_distrib t 1 w
  change t * width (t*m) ≤ 2*(t-1)*w
  rw [Nat.mul_add] at a
  rw [← Nat.mul_assoc] at b
  rw [Nat.mul_assoc,z,Nat.one_mul]
  omega


/-- The trial reads a list of c-bit indices. The assignment list appears
only in probability statements. -/
def tapes (c t : Nat) := assignments (List.range (2^c)) t

theorem tape_length (c t : Nat) : (tapes c t).length = 2^(t*c) := by
  rw [tapes,assignments_length,List.length_range,← Nat.pow_mul,Nat.mul_comm]

theorem assignment_map {α β : Type} (f : α → β) (values : List α) (t : Nat) :
    (assignments values t).map (List.map f) = assignments (values.map f) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [assignments,List.map_flatMap,assignments,← ih,List.flatMap_map]
    simp only [List.map_map,Function.comp_def,List.map_cons]

@[irreducible] def fieldFor (d : Nat) :=
  ensure (alphabet d) (alphabet d) start

theorem field_bounds (d : Nat) :
    alphabet d ≤ (fieldFor d).values.length ∧
    (fieldFor d).values.length ≤ (alphabet d)^2 := by
  have h : 2 ≤ alphabet d := Nat.le_pow (by simp [width])
  have hi : 2 ≤ (alphabet d)^2 := Nat.le_trans h (Nat.le_pow (by decide))
  unfold fieldFor
  exact ensure_bounds _ _ start (by decide) hi (by omega)

def label (d : Nat) := point (fieldFor d).values

theorem label_inj {d n : Nat} (h : n ≤ alphabet d) :
    ∀ i, i<n → ∀ j, j<n → label d i = label d j → i=j :=
  point_injective (fieldFor d).distinct (Nat.le_trans h (field_bounds d).1)

def values (d : Nat) : List (fieldFor d).carrier :=
  (List.range (alphabet d)).map (label d)

theorem values_size (d : Nat) : (values d).length = alphabet d := by
  rw [values,List.length_map,List.length_range]

theorem values_nd (d : Nat) : (values d).Nodup := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp_of_mem
  intro i j hi hj ne eq
  exact ne (label_inj (Nat.le_refl _) i (List.mem_range.mp hi) j (List.mem_range.mp hj) eq)

variable (K : Kernel)

abbrev degree := K.t * M K

def sample (xs : List Nat) : Option Blocks :=
  let d := degree K
  trial K (fieldFor d).param.ct (label d) (xs.map (label d))

theorem enough {m t : Nat} (ht : 0 < t) :
    2*m ≤ alphabet (t*m) := by
  have := large (t*m)
  have := Nat.le_mul_of_pos_left m ht
  omega

theorem sampling_labels (ht : 0<K.t) (small : K.N ≤ 2 * M K) :
    Labels K (label (degree K)) := label_inj (Nat.le_trans small (enough ht))

theorem sample_sound (ht : 0<K.t) (small : K.N ≤ 2*M K)
    {xs : List Nat} {p : Blocks} (ok : sample K xs = some p) : p ∈ valid K :=
  trial_sound K (fieldFor (degree K)).param.ct _ (sampling_labels K ht small) _ ok

theorem sample_bound (ht : 0<K.t) (small : K.N ≤ 2*M K)
    {p : Blocks} (hp : p ∈ valid K) :
    128 * ((tapes (width (degree K)) K.t).countP fun xs => (sample K xs).isNone) <
      (tapes (width (degree K)) K.t).length := by
  let d := degree K
  have wide : 128*degree K < (values d).length := by rw [values_size]; exact large _
  have bound := trial_bound K (fieldFor d).param.ct (label d) (sampling_labels K ht small)
    hp (values d) (values_nd d) wide
  rw [values_size,values,← assignment_map,List.countP_map] at bound
  rw [tapes,assignments_length,List.length_range]
  exact bound

end DualColoring.Direct
