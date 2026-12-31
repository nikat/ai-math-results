import MSSC.PackPartition

/-! Reserve the same three regions and the same number of letters
in every retained column. The reserve covers a short final row as
well as the permitted deviation in each count. -/
namespace MSSC.Edition2.Rows
open Covering

def trim (q D n : Nat) := n/q - (D+1)

def fits (q D u v : Nat) := q*u ≤ v ∧ (0<u → q*(u+(D+1)) ≤ v)

variable {q D x y z t : Nat}

theorem trim_size (q D n : Nat) : fits q D (trim q D n) n := by
  unfold trim fits
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.mul_div_le ..)
  intro pos
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.mul_div_le ..

theorem trim_upper (n : Nat) (pos : 0 < q) : n ≤ q*(trim q D n + (D+2)) := by
  have h : n < q*(n/q+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div n q
    have := Nat.mod_lt n pos
    omega
  exact Nat.le_trans (Nat.le_of_lt h) (Nat.mul_le_mul_left q (by unfold trim; omega))

theorem fits.add (a : fits q D x y) (b : fits q D z t) : fits q D (x+z) (y+t) := by
  refine ⟨by rw [Nat.mul_add]; exact Nat.add_le_add a.1 b.1,?_⟩
  intro pos
  by_cases h : 0 < x
  · rw [Nat.add_right_comm,Nat.mul_add]; exact Nat.add_le_add (a.2 h) b.1
  · rw [Nat.add_assoc,Nat.mul_add]; exact Nat.add_le_add a.1 (b.2 (by omega))

theorem fits.times (a : fits q D x y) (m : Nat) : fits q D (x*m) (y*m) := by
  induction m with
  | zero => simp [fits]
  | succ m ih => rw [Nat.mul_succ,Nat.mul_succ]; exact ih.add a

def trimWord (q D : Nat) (u : Word) := spell fun c => trim q D (u.count c)

theorem word_fit (u : Word) (c : Tint) : fits q D ((trimWord q D u).count c) (u.count c) := by
  rw [trimWord,spell_count]
  exact trim_size ..

theorem word_size (u : Word) : fits q D (trimWord q D u).length u.length := by
  rw [← count_total,← count_total u]
  exact ((word_fit u 0).add (word_fit u 1)).add (word_fit u 2)

theorem word_upper (pos : 0 < q) (u : Word) :
    u.length ≤ q*((trimWord q D u).length+3*(D+2)) := by
  have le := Nat.add_le_add (Nat.add_le_add (trim_upper (D:=D) (u.count 0) pos)
    (trim_upper (D:=D) (u.count 1) pos)) (trim_upper (D:=D) (u.count 2) pos)
  rw [count_total,← Nat.mul_add,← Nat.mul_add] at le
  apply Nat.le_trans le
  rw [trimWord,spell_length]
  apply Nat.mul_le_mul_left
  simp only [colour]
  omega

namespace Task
variable (a : Task) (H : Word)

def core (q D : Nat) := Task.mk (trimWord q D a.g) (trimWord q D a.y)
  (trimWord q D a.z) (trim q D a.b)

theorem core_size : fits q D ((a.core q D).size H) (a.size H) := by
  rw [sizes,sizes]
  exact (((word_size a.g).add (word_size a.y)).add (word_size a.z)).add
    ((trim_size ..).times _)

theorem core_count (c : Tint) :
    fits q D (((a.core q D).all H).count c) ((a.all H).count c) := by
  rw [counts,counts]
  exact (((word_fit a.g _).add (word_fit a.y _)).add (word_fit a.z _)).add
    ((trim_size ..).times _)

theorem core_le {s : Nat} (le : s ≤ q) : ((a.core q D).copies s).Le a := by
  have h (v : Word) : Below (repeatWord s (trimWord q D v)) v := by
    intro c
    rw [repeat_count]
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (word_fit _ _).1
  exact ⟨h _,h _,h _,Nat.le_trans (Nat.mul_le_mul_right _ le) (trim_size ..).1⟩

theorem core_fits {R : Nat} (pos : 0 < q) (size : a.size H < R*q+q) :
    (a.core q D).size H ≤ R := by
  by_cases h : 0 < (a.core q D).size H
  · have ub := (a.core_size (q:=q) (D:=D) H).2 h
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at ub
    rw [Nat.mul_comm R] at size
    exact Nat.le_of_mul_le_mul_left (by omega) pos
  omega

theorem core_gap {R : Nat} (pos : 0 < q) (size : R*q ≤ a.size H) :
    R - (a.core q D).size H ≤ (9+H.length)*(D+2) := by
  have le := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (word_upper (D:=D) pos a.g) (word_upper (D:=D) pos a.y))
    (word_upper (D:=D) pos a.z)) (Nat.mul_le_mul_right H.length (trim_upper (D:=D) a.b pos))
  rw [sizes] at size
  have bound := Nat.le_trans size le
  rw [Nat.mul_comm R,← Nat.mul_add,← Nat.mul_add,Nat.mul_assoc q _ H.length,← Nat.mul_add] at bound
  have b := Nat.le_of_mul_le_mul_left bound pos
  rw [sizes]
  simp only [core,Nat.add_mul,Nat.mul_comm H.length] at b ⊢
  omega

end Task
end MSSC.Edition2.Rows
