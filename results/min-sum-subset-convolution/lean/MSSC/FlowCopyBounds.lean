import MSSC.FlowLayout

/-!
The prologue relocates the first 62 data cells. The rest of the input
tables, if any, can be copied in order to the adjacent destination.
-/
namespace MSSC.RAM.Flow.Copy

open Pack

def remaining (n : Nat) : Nat := 2*2^n - 62

/-- The destination pointer can advance one past the last copied cell. -/
theorem last_addr (n : Nat) {H W : Nat} (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    Addr H W (base n+62+remaining n) := by
  have limit : base n+62+remaining n < 256*2^n := by
    have := Nat.two_pow_pos n
    unfold base remaining
    omega
  have width : (base n+62+remaining n).log2 < n+8 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add, Nat.mul_comm, show 2^8 = 256 from rfl]
    exact limit
  exact ⟨Nat.le_trans limit high,by omega⟩

theorem hi (n : Nat) : 64+remaining n ≤ base n := by
  have := base_room n
  unfold remaining
  omega

theorem separate (n : Nat) : 64+remaining n ≤ base n+62 :=
  Nat.le_trans (hi n) (Nat.le_add_right ..)

private theorem unchanged {n i : Nat} {s m : Mem}
    (lay : Layout n s m) (lt : i < remaining n) : m (64+i) = s (64+i) := by
  have := hi n
  have data := lay.data (64+i) (by omega) (by omega)
  rw [home,ite_eq_right (by omega)] at data
  exact data

theorem source {n β W : Nat} {m : Mem} {f g : Table n}
    (hf : Bounded β f) (hg : Bounded β g)
    (lay : Layout n (initial n β f g).mem m) (bits : β+2 ≤ W) :
    ∀ i, i < remaining n → Data W (m (64+i)) := by
  intro i lt
  rw [unchanged lay lt]
  exact Nat.le_trans (Kron.width_of_pow (initial_bound hf hg (by omega))) bits

/-- After the tail copy, both tables occupy consecutive cells at the base. -/
theorem combined {n β : Nat} {s t : Mem} {f g : Table n}
    (lay : Layout n (initial n β f g).mem s)
    (copy : ∀ i : Nat, i < remaining n → t (base n+62+i) = s (64+i))
    (rest : ∀ j, (j < 2 ∨ 8 ≤ j) →
      (j < base n+62 ∨ base n+62+remaining n ≤ j) → t j = s j) :
    ∀ i, i < 2*2^n → t (base n+i) = (initial n β f g).mem (2+i) := by
  intro i lt
  by_cases short : i < 62
  · have room := base_room n
    have data := lay.data (2+i) (by omega) (by omega)
    rw [rest _ (by omega) (by omega)]
    rw [home,ite_eq_left (by omega),show 2+i-2=i by omega] at data
    exact data
  · have tail : i-62 < remaining n := by unfold remaining; omega
    rw [show base n+i = base n+62+(i-62) by omega,copy _ tail,unchanged lay tail,
      show 64+(i-62) = 2+i by omega]

end MSSC.RAM.Flow.Copy
