import MSSC.FlowStep

/-! Pack two signed words in one nonnegative integer. The magnitude
of the second word is the offset from the preceding square. -/
namespace MSSC.RAM.Flow.Pack

def pair (x y : Int) : Int :=
  let a := x.natAbs
  let b := y.natAbs
  ((4*((a+b)*(a+b)+b) + (if 0 < x then 2 else 0) +
    (if 0 < y then 1 else 0) : Nat) : Int)

def unpair (z : Int) : Int × Int :=
  let n := z.toNat
  let q := n / 4
  let s := q.sqrt
  let b := q - s*s
  let a := s - b
  (if 2 ≤ n % 4 then (a : Int) else -(a : Int),
   if n % 2 = 1 then (b : Int) else -(b : Int))

def left (z : Int) : Int := (unpair z).1
def right (z : Int) : Int := (unpair z).2

theorem pair_nonneg (x y : Int) : 0 ≤ pair x y := Int.natCast_nonneg _

private theorem sqrt_offset (a b : Nat) : ((a+b)*(a+b)+b).sqrt = a+b := by
  let q := (a+b)*(a+b)+b
  change q.sqrt = a+b
  have lo : (a+b)*(a+b) ≤ q := Nat.le_add_right _ _
  have hi : q < (a+b+1)*(a+b+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    unfold q
    omega
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have le := Nat.mul_self_le_mul_self (show a+b+1 ≤ q.sqrt by omega)
    exact Nat.not_le_of_lt hi (Nat.le_trans le (Nat.sqrt_le q))
  · apply Nat.le_of_not_gt
    intro h
    have le := Nat.mul_self_le_mul_self (show q.sqrt+1 ≤ a+b by omega)
    exact Nat.not_le_of_lt (Nat.lt_succ_sqrt q) (Nat.le_trans le lo)

theorem unpair_pair (x y : Int) : unpair (pair x y) = (x,y) := by
  let n := (pair x y).toNat
  have q : n / 4 = (x.natAbs+y.natAbs)*(x.natAbs+y.natAbs)+y.natAbs := by
    simp only [n,pair,Int.toNat_natCast]
    split <;> split <;> omega
  have sx : 2 ≤ n % 4 ↔ 0 < x := by
    simp only [n,pair,Int.toNat_natCast]
    split <;> split <;> omega
  have sy : n % 2 = 1 ↔ 0 < y := by
    simp only [n,pair,Int.toNat_natCast]
    split <;> split <;> omega
  simp only [unpair,← show n = (pair x y).toNat from rfl,q,sqrt_offset,sx,sy]
  apply Prod.ext <;> dsimp only <;> split <;> omega

theorem left_pair (x y : Int) : left (pair x y) = x := by rw [left,unpair_pair]
theorem right_pair (x y : Int) : right (pair x y) = y := by rw [right,unpair_pair]

theorem pair_bound {x y : Int} {w : Nat} (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    (pair x y).natAbs ≤ 2^(2*w+5) := by
  have sq := Nat.mul_self_le_mul_self (Nat.add_le_add hx hy)
  rw [Nat.add_mul (2^w) (2^w),Nat.mul_add (2^w) (2^w)] at sq
  have pos := Nat.two_pow_pos w
  have le := Nat.le_mul_of_pos_left (2^w) pos
  simp only [pair,Int.natAbs_natCast]
  rw [Nat.pow_add,Nat.mul_comm 2 w,Nat.pow_mul,Nat.pow_two,show 2^5 = 32 from rfl]
  split <;> split <;> omega

end MSSC.RAM.Flow.Pack
