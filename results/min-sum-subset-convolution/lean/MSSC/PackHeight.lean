import MSSC.PackMenuCharge

/-! Choose the rectangle height after the fixed local letter.
The column count is the integer quotient n/R. -/
namespace MSSC.Edition2.Rows

def height (L : Nat) := L^6

theorem height_pos {L : Nat} (u : 2 ≤ L) : 0 < height L := Nat.pow_pos (by omega)

def deck (t : Task) (H : Word) (L : Nat) (u : 2 ≤ L)
    (big : height L ^ 2 ≤ t.size H) : Deck :=
  let R := height L
  let q := t.size H / R
  have pos : 0 < R := height_pos u
  have le : R ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by rw [← Nat.pow_two]; exact big)
  ⟨t,H,R,q,L^4,Nat.lt_of_lt_of_le pos le,Nat.pow_pos (by omega),Nat.mul_div_le ..,by
    have a := Nat.mod_add_div (t.size H) R
    have b := Nat.mod_lt (t.size H) pos
    unfold q at *
    omega⟩

theorem height_eq (L : Nat) : height L = L * (L * L^4) := by
  rw [height,Nat.pow_succ',Nat.pow_succ' (n:=4)]

theorem height_square (L q : Nat) :
    height L * q * height L = q * L^4 * (L^4)^2 := by
  rw [height,Nat.mul_right_comm,← Nat.pow_add,Nat.mul_assoc q,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.mul_comm ..

theorem balanced {t : Task} {H : Word} {L : Nat} {u : 2 ≤ L}
    {big : height L ^ 2 ≤ t.size H} : (deck t H L u big).Balanced := by
  let d := deck t H L u big
  have two : 2 ≤ L^4 := by
    apply Nat.le_trans u
    exact Nat.le_self_pow (by decide) _
  have ratio : 2*L^4 ≤ height L := by
    rw [height_eq,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans u (Nat.le_mul_of_pos_right _ (by omega)))
  refine ⟨two,ratio,?_⟩
  have ns (x y : Nat) : x-(x-y) ≤ y := by omega
  have b : d.q-d.s ≤ d.R*d.q/d.D^2 := ns d.q _
  have a := Nat.le_trans (Nat.mul_le_mul_right (d.D^2) b) (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) d.dev)
  rw [Nat.mul_right_comm (d.q-d.s)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_of_eq (height_square L d.q))

theorem height_bound (L : Nat) (pos : 0 < L) :
    32 * height L ≤ 2^(11*L) := by
  have a : L ≤ 2^L := Nat.le_of_lt Nat.lt_two_pow_self
  have b : 32 ≤ 2^(5*L) := by
    apply Nat.pow_le_pow_right (n:=2) (i:=5) (by decide)
    omega
  rw [show 11*L=5*L+L*6 by omega,Nat.pow_add,Nat.pow_mul _ L 6]
  exact Nat.mul_le_mul b (Nat.pow_le_pow_left a _)

end MSSC.Edition2.Rows
