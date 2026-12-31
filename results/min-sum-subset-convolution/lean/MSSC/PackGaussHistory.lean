import MSSC.PackGaussSwitch

/-! A packed history stores two w-bit words for each input column.
The first is the previous rank and the second is the column in
the current coordinate system. The histories include width zero. -/
namespace MSSC.Edition2.Gauss
open Binary

def row (w a i : Nat) := min w (part w a (2*i))
def col (w a i : Nat) := part w a (2*i+1)
def move (w a i : Nat) := pivot (row w a i) (col w a i)
def more (r c : Nat) := if c < 2^r then r else r+1
def size (w a i : Nat) :=
  if i = 0 then 0 else more (row w a (i-1)) (col w a (i-1))

def applyTo (w a x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => move w a i (applyTo w a x i)
def undo (w a : Nat) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => undo w a i (move w a i x)
def embed (w a k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => embed w a k i + 2^i * (if col w a i < 2^row w a i then 0 else k/2^row w a i%2)

def put (w a i x : Nat) := a + 2^(w*i)*x
def addRow (w a i r c : Nat) := put w (put w a (2*i) r) (2*i+1) c

theorem part_lt (w a i : Nat) : part w a i < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem size_le (w a i : Nat) : size w a i ≤ w := by
  have cap (k : Nat) : more (row w a k) (col w a k) ≤ w := by
    unfold more
    split
    · exact Nat.min_le_left ..
    · have := part_lt w a (2*k+1)
      unfold col at *
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge fun h =>
        by have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega)
  unfold size
  split
  · omega
  exact cap _

theorem put_lt {w a i x : Nat} (ha : a < 2^(w*i)) (hx : x < 2^w) :
    put w a i x < 2^(w*(i+1)) := by
  have h := Nat.mul_le_mul_left (2^(w*i)) hx
  rw [Nat.mul_succ] at h
  rw [put,Nat.mul_succ,Nat.pow_add]
  omega

theorem put_last {w a i x : Nat} (ha : a < 2^(w*i)) (hx : x < 2^w) :
    part w (put w a i x) i = x := by
  rw [part,put,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt ha,
    Nat.zero_add,Nat.mod_eq_of_lt hx]

theorem put_earlier {i j : Nat} (w a x : Nat) (lt : j < i) :
    part w (put w a i x) j = part w a j := by
  obtain ⟨m,hm⟩ := (show 2^(w*(j+1)) ∣ 2^(w*i) from
    Nat.pow_dvd_pow _ (Nat.mul_le_mul_left w lt))
  rw [part_mod,part_mod,put,hm,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem apply_lt {w x : Nat} (a i : Nat) (hx : x < 2^w) : applyTo w a x i < 2^w := by
  induction i with
  | zero => exact hx
  | succ i ih => exact pivot_lt _ (part_lt ..) ih

theorem embed_lt (w a k i : Nat) : embed w a k i < 2^i := by
  induction i with
  | zero => exact Nat.two_pow_pos 0
  | succ i ih =>
    rw [embed,Nat.pow_succ]
    split
    · omega
    have h : k/2^row w a i%2 = 0 ∨ k/2^row w a i%2 = 1 := by omega
    rcases h with h|h <;> rw [h] <;> omega

end MSSC.Edition2.Gauss
