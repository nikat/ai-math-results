import MSSC.PackWeight

/-! Fixed layers eliminate binary carries. This also excludes carry
out of the top position when only the low d digits are observed. -/
namespace MSSC.Edition2.Suffix

def cell (x j : Nat) := x/2^j%2

def Union (d x y z : Nat) := ∀ j < d, cell x j + cell y j = cell z j

def carry (x y j : Nat) := (x+y)/2^j - (x/2^j+y/2^j)

variable (x y : Nat)

theorem div_le (j : Nat) : x/2^j+y/2^j ≤ (x+y)/2^j := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)

theorem carry_zero : carry x y 0 = 0 := by simp [carry]

theorem carry_bit (j : Nat) : cell x j + cell y j + carry x y j =
    cell (x+y) j + 2*carry x y (j+1) := by
  have a := div_le x y j
  have b := div_le x y (j+1)
  unfold carry cell
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at b ⊢
  omega

theorem ones_succ (x d : Nat) : ones (d+1) x = ones d x + cell x d := rfl

theorem carries (d : Nat) :
    ones d x + ones d y = ones d (x+y) +
      nsum (fun j => carry x y (j+1)) d + carry x y d := by
  induction d with
  | zero => simp [carry_zero,ones,nsum]
  | succ d ih =>
    rw [ones_succ,ones_succ,ones_succ,nsum]
    have := carry_bit x y d
    omega

theorem zero_sum {f : Nat → Nat} {d : Nat} (h : nsum f d = 0) (i : Nat) (lt : i < d) :
    f i = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [nsum] at h
    by_cases e : i = d
    · subst i; omega
    exact ih (by omega) (by omega)

theorem no_carry {d : Nat} (h : ones d x + ones d y = ones d (x+y)) :
    ∀ i ≤ d, carry x y i = 0 := by
  have a := carries x y d
  intro i hi
  cases i with
  | zero => exact carry_zero ..
  | succ i => exact zero_sum (f:=fun j => carry x y (j+1)) (d:=d) (by omega) i hi

theorem mod_cell {u v d : Nat} (h : u%2^d = v%2^d) (j : Nat) (lt : j < d) :
    cell u j = cell v j := by
  apply Binary.bit_eq
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] using
    congrArg (fun t => Nat.testBit t j) h

theorem exact {d z : Nat} (xlt : x < 2^d) (ylt : y < 2^d) (zlt : z < 2^d)
    (h : (x+y)%2^d = z) (weight : ones d x + ones d y = ones d z) :
    x+y = z ∧ Union d x y z := by
  have bits : ∀ j < d, cell (x+y) j = cell z j :=
    mod_cell (h.trans (Nat.mod_eq_of_lt zlt).symm)
  have weights : ones d (x+y) = ones d z := nsum_congr bits
  have c := no_carry x y (weight.trans weights.symm)
  have top := c d (Nat.le_refl d)
  rw [carry,Nat.div_eq_of_lt xlt,Nat.div_eq_of_lt ylt,Nat.zero_add,Nat.sub_zero] at top
  have e := Nat.div_add_mod (x+y) (2^d)
  rw [top,h,Nat.mul_zero,Nat.zero_add] at e
  refine ⟨e.symm,fun j hj => ?_⟩
  have a := carry_bit x y j
  rw [c j (Nat.le_of_lt hj),c (j+1) hj,bits j hj] at a
  omega

theorem of_union {d z : Nat} (h : Union d x y z) : x%2^d + y%2^d = z%2^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    have prev := ih fun j hj => h j (by omega)
    have f (v : Nat) : v%2^(d+1) = 2^d*cell v d + v%2^d := by
      have e := Nat.div_add_mod (v%(2^d*2)) (2^d)
      rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at e
      rw [Nat.pow_succ]
      exact e.symm
    rw [f x,f y,f z,← h d (by omega),Nat.mul_add,← prev]
    omega

end MSSC.Edition2.Suffix
