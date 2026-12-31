import MSSC.PackBinaryAction

/-! Adding a column to the image. If its current coordinates c
do not fit in r bits, one linear involution exchanges c with 2^r
and fixes every smaller word. No pivot permutation is required. -/
namespace MSSC.Edition2.Gauss

def parity (r c x : Nat) : Bool :=
  x.testBit r ^^ (if c.testBit r then false else x.testBit c.log2)

def pivot (r c x : Nat) : Nat :=
  if c < 2^r then x
  else if parity r c x then x ^^^ (2^r ^^^ c) else x

theorem parity_xor (r c x y : Nat) :
    parity r c (x ^^^ y) = (parity r c x ^^ parity r c y) := by
  simp only [parity,Nat.testBit_xor]
  cases c.testBit r <;> cases x.testBit r <;> cases y.testBit r <;>
    cases x.testBit c.log2 <;> cases y.testBit c.log2 <;> rfl

theorem parity_basis {r c : Nat} (h : 2^r ≤ c) : parity r c (2^r) = true := by
  have pos : c ≠ 0 := by have := Nat.two_pow_pos r; omega
  by_cases eq : r = c.log2
  · simp [parity,eq,Nat.testBit_log2 pos]
  · simp [parity,eq]

theorem parity_col {r c : Nat} (h : 2^r ≤ c) : parity r c c = true := by
  have pos : c ≠ 0 := by have := Nat.two_pow_pos r; omega
  unfold parity
  rw [Nat.testBit_log2 pos]
  cases c.testBit r <;> rfl

theorem pivot_xor (r c x y : Nat) :
    pivot r c (x ^^^ y) = pivot r c x ^^^ pivot r c y := by
  unfold pivot
  rw [parity_xor]
  by_cases h : c < 2^r
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  have swap (x y z : Nat) : (x ^^^ z) ^^^ y = (x ^^^ y) ^^^ z := by
    rw [Nat.xor_assoc,Nat.xor_comm z y,Nat.xor_assoc]
  generalize 2^r ^^^ c = d
  cases parity r c x <;> cases parity r c y
  · rfl
  · exact Nat.xor_assoc _ _ _
  · exact (swap _ _ _).symm
  · change x ^^^ y = (x ^^^ d) ^^^ (y ^^^ d)
    rw [← Nat.xor_assoc,swap x y d,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem involution (r c x : Nat) : pivot r c (pivot r c x) = x := by
  by_cases h : c < 2^r
  · simp [pivot,h]
  have zero : parity r c (2^r ^^^ c) = false := by
    rw [parity_xor,parity_basis (Nat.le_of_not_gt h),parity_col (Nat.le_of_not_gt h)]
    rfl
  cases hp : parity r c x <;> simp [pivot,h,hp,parity_xor,zero,Nat.xor_assoc]

theorem exchange {r c : Nat} (h : 2^r ≤ c) : pivot r c (2^r) = c := by
  simp [pivot,Nat.not_lt.mpr h,parity_basis h,← Nat.xor_assoc]

theorem unchanged {r x : Nat} (c : Nat) (hx : x < 2^r) : pivot r c x = x := by
  by_cases h : c < 2^r
  · simp [pivot,h]
  have pos : c ≠ 0 := by omega
  have le := (Nat.le_log2 pos).mpr (Nat.le_of_not_gt h)
  have lt := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  simp [pivot,parity,Nat.testBit_lt_two_pow hx,Nat.testBit_lt_two_pow lt]

theorem pivot_lt {w x c : Nat} (r : Nat) (hc : c < 2^w) (hx : x < 2^w) :
    pivot r c x < 2^w := by
  unfold pivot
  split
  · exact hx
  · split
    · exact Nat.xor_lt_two_pow hx (Nat.xor_lt_two_pow (by omega) hc)
    · exact hx

end MSSC.Edition2.Gauss
