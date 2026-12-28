import DualColoring.Bits
import DualColoring.Quadratic

/-!
# A computable supply of field elements

Start with two elements and stop at the first quadratic extension reaching
the threshold. This realizes the field hypothesis of the decision theorem.
The final sample space is the entire field. Its order is at most the square
of the threshold, and the preceding field is smaller than the threshold.
-/
namespace DualColoring.Binary
open Lean.Grind

structure Supply where
  carrier : Type
  [field : Field carrier]
  [dec : DecidableEq carrier]
  param : Parameter carrier
  values : List carrier
  distinct : values.Nodup
  complete : ∀ x, x ∈ values
  bits : Nat
  order : values.length = 2 ^ bits

attribute [instance] Supply.field Supply.dec

def start : Supply where
  carrier := Bit
  param := ⟨bit_ct,1,bit_good⟩
  values := bitValues
  distinct := bitValues_nodup
  complete := mem_bitValues
  bits := 1
  order := rfl

variable {F : Type} [Field F]

def pairs (p : Parameter F) (xs : List F) : List (Quad p) :=
  xs.flatMap fun x => xs.map fun y => ⟨x,y⟩

theorem pairs_length (p : Parameter F) (xs : List F) :
    (pairs p xs).length = xs.length * xs.length := by
  have aux (l : List F) :
      (l.flatMap fun x => xs.map fun y => (⟨x,y⟩ : Quad p)).length = l.length * xs.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  exact aux xs

theorem pairs_nodup (p : Parameter F) {xs : List F} (h : xs.Nodup) :
    (pairs p xs).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => ?_, ?_⟩
  · exact h.map (fun y => (⟨x,y⟩ : Quad p)) (fun _ _ ne e => ne (congrArg Quad.hi e))
  · apply List.Pairwise.imp _ h
    intro i j ne x hx y hy e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Quad.lo e)

def extend (B : Supply) : Supply where
  carrier := Quad B.param
  param := nextParam B.param
  values := pairs B.param B.values
  distinct := pairs_nodup B.param B.distinct
  complete := by
    intro x
    exact List.mem_flatMap.mpr ⟨x.lo, B.complete _, List.mem_map.mpr ⟨x.hi,B.complete _,rfl⟩⟩
  bits := B.bits + B.bits
  order := by rw [pairs_length, B.order, Nat.pow_add]

theorem extend_length (B : Supply) :
    (extend B).values.length = B.values.length * B.values.length :=
  pairs_length _ _

def ensure (m : Nat) : Nat → Supply → Supply
  | 0, B => B
  | k+1, B => if B.values.length < m then ensure m k (extend B) else B

theorem ensure_bounds (m k : Nat) (B : Supply) (lo : 2 ≤ B.values.length)
    (hi : B.values.length ≤ m^2) (fuel : m ≤ B.values.length + k) :
    m ≤ (ensure m k B).values.length ∧ (ensure m k B).values.length ≤ m^2 := by
  induction k generalizing B with
  | zero => exact ⟨by simpa [ensure] using fuel, hi⟩
  | succ k ih =>
    rw [ensure]
    by_cases lt : B.values.length < m
    · rw [if_pos lt]
      have step := Nat.mul_le_mul_right B.values.length lo
      rw [Nat.two_mul] at step
      apply ih
      · rw [extend_length]; omega
      · rw [extend_length, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      · rw [extend_length]; omega
    · rw [if_neg lt]; exact ⟨by omega,hi⟩

def sampleField (n : Nat) : Supply := ensure (128 * (n+1)) (128 * (n+1)) start

theorem sample_bounds (n : Nat) :
    128 * (n+1) ≤ (sampleField n).values.length ∧
    (sampleField n).values.length ≤ (128 * (n+1))^2 := by
  have h : 2 ≤ 128 * (n+1) := by omega
  have hh : 2 ≤ (128 * (n+1))^2 := Nat.le_trans h (Nat.le_pow (by decide))
  exact ensure_bounds _ _ start (by decide) hh (by omega)

end DualColoring.Binary
