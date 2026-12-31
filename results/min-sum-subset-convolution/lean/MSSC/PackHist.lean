import MSSC.PackDeficiency
import MSSC.NearCover
import MSSC.TierArrange

/-! Histogram operations used by each fixed-height column table.
All bounds use integer type counts, including empty classes. -/
namespace MSSC.Edition2.Rows
open Covering

abbrev Word := List Tint

def spell (f : Tint → Nat) : Word :=
  List.replicate (f 0) 0 ++ List.replicate (f 1) 1 ++ List.replicate (f 2) 2

theorem spell_count (f : Tint → Nat) (c : Tint) : (spell f).count c = f c := by
  have h : c=0 ∨ c=1 ∨ c=2 := by unfold Tint at *; omega
  rcases h with rfl|rfl|rfl <;> simp [spell,List.count_replicate]

theorem spell_length (f : Tint → Nat) : (spell f).length = colour f := by
  simp only [spell,List.length_append,List.length_replicate,colour]

def Below (u v : Word) := ∀ c : Tint, u.count c ≤ v.count c

def minus (u v : Word) : Word := spell fun c => u.count c - v.count c

def repeatWord (k : Nat) (u : Word) := (List.replicate k u).flatten

theorem repeat_count (k : Nat) (u : Word) (c : Tint) :
    (repeatWord k u).count c = k * u.count c := by
  simp [repeatWord,List.count_flatten,List.sum_replicate_nat]

theorem repeat_length (k : Nat) (u : Word) :
    (repeatWord k u).length = k*u.length := by
  simp [repeatWord,List.length_flatten,List.sum_replicate_nat]

theorem minus_perm {u v : Word} (le : Below u v) :
    v.Perm (u ++ minus v u) := by
  apply List.perm_iff_count.mpr
  intro c
  rw [List.count_append,minus,spell_count,Nat.add_sub_of_le (le c)]

theorem Below.length {u v : Word} (le : Below u v) : u.length ≤ v.length := by
  have h := (minus_perm le).length_eq
  rw [List.length_append] at h
  omega

theorem Below.mass {u v : Word} (le : Below u v) : classCount u ≤ classCount v := by
  have h := partCount_le [u,minus v u]
  simp only [partCount,Nat.mul_one,List.flatten_cons,List.flatten_nil,List.append_nil,
    ← classCount_perm (minus_perm le)] at h
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (classCount_pos _)) h

theorem mass_cons (c : Tint) (x : Word) :
    classCount (c::x) ≤ (x.length+1)*classCount x := by
  apply Nat.le_of_mul_le_mul_right _ (mult_pos x)
  calc
    _ ≤ classCount (c::x)*mult (c::x) := by
      rw [mult_cons]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by rw [classCount_mul,Nat.mul_assoc,classCount_mul,List.length_cons,fact]

theorem mass_join (u v : Word) {R : Nat} (le : u.length+v.length ≤ R) :
    classCount (u++v) ≤ R^u.length * classCount v := by
  induction u with
  | nil => simp
  | cons c u ih =>
    rw [List.length_cons] at le
    rw [List.cons_append,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    apply Nat.le_trans (mass_cons c _)
    exact Nat.mul_le_mul (by rw [List.length_append]; omega) (ih (by omega))

theorem part_repeat (u : Word) (k : Nat) :
    partCount (List.replicate k u) = classCount u ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,partCount,ih,Nat.pow_succ']

theorem mass_repeat (u : Word) (k : Nat) :
    classCount u ^ k ≤ classCount (repeatWord k u) := by
  rw [← part_repeat]
  exact partCount_le _

theorem mass_enlarge {u v : Word} {s R J : Nat} (len : u.length ≤ R)
    (size : ∀ c, v.count c ≤ s * (u.count c + J)) :
    classCount v ≤ ((R+3*J+1)^(2+3*J)*classCount u)^s := by
  let z := spell fun _ => J
  have hz : z.length = 3*J := by rw [show z = _ from rfl,spell_length]; simp [colour]; omega
  have le : Below v (repeatWord s (z++u)) := by
    intro c
    rw [repeat_count,List.count_append,Nat.add_comm]
    simp only [z,spell_count]
    exact size c
  apply Nat.le_trans le.mass
  apply Nat.le_trans (classCount_repeat (z++u) s)
  apply Nat.pow_le_pow_left
  rw [Nat.pow_add,Nat.mul_assoc]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by rw [List.length_append];omega) _)
  rw [← hz]
  exact mass_join _ _ (by omega)

end MSSC.Edition2.Rows
