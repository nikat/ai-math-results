import MSSC.PackXor

/-! Encode all columns of a linear map in one integer. The i-th
column occupies positions wi through w(i+1)-1. The zero-width case
uses radix one and has the unique encoding zero. -/
namespace MSSC.Edition2
open Mask RAM.Flow.Butterfly
namespace Binary

variable {w : Nat}

def map (f : Addr w → Int) (i : Nat) := Columns.choose i (fun _ => f)
def col (f : Addr w → Int) (i : Nat) :=
  Columns.minimize w (Columns.score (map f i) (fun _ => f))

def matrix (f : Addr w → Int) : Nat → Nat
  | 0 => 0
  | i+1 => matrix f i + 2^(w*i) * offset (col f i)

def part (w e i : Nat) := e / 2^(w*i) % 2^w

theorem matrix_lt (f : Addr w → Int) (t : Nat) : matrix f t < 2^(w*t) := by
  induction t with
  | zero => simp [matrix]
  | succ t ih =>
    have h := Nat.mul_le_mul_left (2^(w*t)) (offset_lt (col f t))
    rw [Nat.mul_succ] at h
    rw [matrix,Nat.mul_succ,Nat.pow_add]
    omega

theorem matrix_last (f : Addr w → Int) (i : Nat) :
    part w (matrix f (i+1)) i = offset (col f i) := by
  rw [part,matrix,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (matrix_lt f i),Nat.zero_add,Nat.mod_eq_of_lt (offset_lt _)]

theorem part_mod (w e i : Nat) : part w e i = (e%2^(w*(i+1)))/2^(w*i) := by
  unfold part
  rw [Nat.mul_succ,Nat.pow_add,Nat.mod_mul_right_div_self]

theorem matrix_part (f : Addr w → Int) {t i : Nat} (lt : i < t) :
    part w (matrix f t) i = offset (col f i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : i = t
    · exact eq.symm ▸ matrix_last f t
    have h := ih (by omega)
    have len := Nat.mul_le_mul_left w (show i+1 ≤ t by omega)
    have div : 2^(w*(i+1)) ∣ 2^(w*t) := Nat.pow_dvd_pow _ len
    obtain ⟨m,hm⟩ := div
    rw [part_mod] at h ⊢
    rw [matrix,hm,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact h

def act (w e j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => act w e j i ^^^ (j/2^i%2 * part w e i)

theorem term_lt (w e j i : Nat) : j/2^i%2 * part w e i < 2^w := by
  have digit : j/2^i%2 ≤ 1 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ digit)
    (by rw [Nat.one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _))

theorem act_lt (w e j i : Nat) : act w e j i < 2^w := by
  induction i with
  | zero => exact Nat.two_pow_pos _
  | succ i ih => exact Nat.xor_lt_two_pow ih (term_lt ..)

theorem act_image (f : Addr w → Int) (t j i : Nat) (small : i ≤ t) :
    act w (matrix f t) j i = offset (map f i (unravel i (j%2^i))) := by
  induction i with
  | zero =>
    have z : offset (zeroAddr w) = 0 := by
      clear f
      induction w with
      | zero => rfl
      | succ w ih => exact ih
    exact z.symm
  | succ i ih =>
    have eq := Nat.div_add_mod (j%(2^i*2)) (2^i)
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at eq
    have low := Nat.mod_lt j (Nat.two_pow_pos i)
    rw [act,ih (by omega),matrix_part f (by omega),Nat.pow_succ,←eq,unravel]
    have bit : j/2^i%2 = 0 ∨ j/2^i%2 = 1 := by omega
    rcases bit with h|h
    · rw [h,Nat.mul_zero,Nat.zero_add,Nat.zero_mul,Nat.xor_zero,ite_eq_left low]
      rfl
    · rw [h,Nat.mul_one,Nat.one_mul,ite_eq_right (by omega),Nat.add_sub_cancel_left]
      exact (xor_offset (map f i _) (col f i)).symm

theorem act_full (f : Addr w → Int) (t : Nat) (a : Addr t) :
    act w (matrix f t) (offset a) t = offset (map f t a) := by
  rw [act_image f t _ _ (Nat.le_refl _), Nat.mod_eq_of_lt (offset_lt _),unravel_offset]

end Binary
end MSSC.Edition2
