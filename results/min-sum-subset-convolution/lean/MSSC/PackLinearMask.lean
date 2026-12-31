import MSSC.PackGauss
import MSSC.PackMaskRead

/-! A binary map given by its action on masks can be compiled
back to its columns. This includes projection onto the free positions
of the outer prefix and onto the varying positions of a cell. -/
namespace MSSC.Edition2.Masks
open Binary MSSC.Edition2.Suffix

def columns (w : Nat) (f : Nat → Nat) (t : Nat) : Nat :=
  nsum (fun i => 2^(w*i) * f (2^i)) t

theorem columns_succ (w : Nat) (f : Nat → Nat) (t : Nat) :
    columns w f (t+1) = columns w f t + 2^(w*t) * f (2^t) := rfl

variable {w e t i : Nat} {f : Nat → Nat}

theorem columns_lt (cap : ∀ j, f j < 2^w) (t : Nat) : columns w f t < 2^(w*t) := by
  induction t with
  | zero => simp [columns,nsum]
  | succ t ih =>
    have h := Nat.mul_le_mul_left (2^(w*t)) (cap (2^t))
    rw [Nat.mul_succ] at h
    rw [columns_succ,Nat.mul_succ,Nat.pow_add]
    omega

theorem part_columns (cap : ∀ j, f j < 2^w) (hi : i < t) :
    part w (columns w f t) i = f (2^i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : i=t
    · subst i
      rw [part,columns_succ,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (columns_lt cap _),Nat.zero_add,Nat.mod_eq_of_lt (cap _)]
    have h := ih (by omega)
    have div : 2^(w*(i+1)) ∣ 2^(w*t) :=
      Nat.pow_dvd_pow _ (Nat.mul_le_mul_left w (by omega))
    obtain ⟨m,hm⟩ := div
    rw [part_mod] at h ⊢
    rw [columns_succ,hm,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact h

def Linear (f : Nat → Nat) := ∀ x y, f (x ^^^ y) = f x ^^^ f y

theorem Linear.zero (h : Linear f) : f 0 = 0 := by simpa using h 0 0

theorem Linear.bit (h : Linear f) (x i y : Nat) :
    f (cell x i * y) = cell x i * f y := by
  rcases binary x i with k|k <;> simp [k,h.zero]

theorem act_linear (w e t : Nat) : Linear (fun j => act w e j t) := by
  intro x y
  change act w e (x ^^^ y) t = act w e x t ^^^ act w e y t
  induction t with
  | zero => simp [act]
  | succ t ih =>
    rw [act,act,act,ih,xor_digit]
    have swap (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
      rw [← Nat.xor_assoc, Nat.xor_comm a b,Nat.xor_assoc]
    rcases binary x t with a|a <;> rcases binary y t with b|b <;>
      unfold cell at a b <;> simp [a,b,Nat.xor_assoc,swap,Nat.xor_comm]

theorem columns_apply (lin : Linear f) (cap : ∀ j, f j < 2^w) (j : Nat) (le : i ≤ t) :
    act w (columns w f t) j i = f (j%2^i) := by
  induction i with
  | zero => simp [act,Nat.mod_one,lin.zero]
  | succ i ih =>
    have s := Nat.div_add_mod (j%(2^i*2)) (2^i)
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at s
    rw [act,ih (by omega),part_columns cap le,Nat.pow_succ,←s,
      Gauss.append_xor _ (Nat.mod_lt _ (Nat.two_pow_pos _)),lin,
      Nat.mul_comm (2^i),Nat.xor_comm]
    exact congrArg (fun z => z ^^^ f (j%2^i)) (lin.bit j i (2^i)).symm

theorem Linear.apply {j : Nat} (h : Linear f) (cap : ∀ j, f j < 2^w) (hj : j < 2^t) :
    act w (columns w f t) j t = f j := by
  rw [columns_apply h cap j (Nat.le_refl _),Nat.mod_eq_of_lt hj]

theorem Linear.kernel (h : Linear f) (cap : ∀ j, f j < 2^w) (t : Nat) :
    (List.range (2^t)).countP (fun j => f j == 0) = 2^(t-Gauss.rank w (columns w f t) t) := by
  rw [← Gauss.kernel]
  apply List.countP_congr
  intro j hj
  rw [h.apply cap (List.mem_range.mp hj)]

end MSSC.Edition2.Masks
