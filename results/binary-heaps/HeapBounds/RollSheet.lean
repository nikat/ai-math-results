import HeapBounds.RollRadix

/-! Exact integer sums of products of two child fields, at all age
pairs. The coefficients have one common bound independent of the
histogram. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


set_option exponentiation.threshold 4096
namespace Wide

def lane : ℕ := 2^544
def mask : ℕ := 2^130
def maximum : ℕ := 2^280

abbrev Slot := Option Pay

def input (p : Slot) (x i : ℕ) : ℕ :=
  match p with
  | none => 31*15*14*7*6*2*403620*15^8
  | some z => 31*15*14*7*6*2*Small.digit (Small.packed x z) i * 15^(8-i)

def code (s : ℤ) (v : Data) : Slot → ℤ
  | none => s
  | some z => v z

theorem input_eq (p : Slot) (x i : ℕ) :
    (input p x i : ℤ) = code Small.denom (Small.cost x i) p := by
  cases p
  · simp only [input,code]; decide
  · simp only [input,code,Small.cost,Small.adjustScale]
    push_cast
    rfl

theorem input_le (p : Slot) (x i : ℕ) : input p x i ≤ mask := by
  cases p
  · simp only [input]; decide
  · rename_i z
    have e : Small.digit (Small.packed x z) i ≤ Small.span :=
      (Nat.mod_lt _ (by decide : 0 < Small.span)).le
    have f : (15:ℕ)^(8-i) ≤ 15^8 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ e) f).trans (by decide)

def width : Slips → ℕ
  | [] => 0
  | (_,_,n)::s => n + width s

def amountAt (p q : Slot) (k : ℕ) : Slips → ℕ
  | [] => 0
  | (x,y,n)::s => n*pair (input p x) (input q y) k + amountAt p q k s

def weighted (p q : Slot) : Slips → ℕ
  | [] => 0
  | (x,y,n)::s =>
    n*(digits lane (input p x) 9 * digits (lane^9) (input q y) 9) + weighted p q s

theorem amount_le (p q : Slot) (k : ℕ) (s : Slips) :
    amountAt p q k s ≤ width s * (mask*mask) := by
  induction s with
  | nil => simp [amountAt,width]
  | cons a s ih =>
    rcases a with ⟨x,y,n⟩
    rw [amountAt,width,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (input_le _ _ _) (input_le _ _ _))) ih

theorem weighted_eq (p q : Slot) (s : Slips) :
    weighted p q s = digits lane (fun k => amountAt p q k s) 81 := by
  induction s with
  | nil =>
    have e (n : ℕ) : digits lane (fun _ => 0) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [digits,ih]; simp
    exact (e 81).symm
  | cons a s ih =>
    rcases a with ⟨x,y,n⟩
    simp only [weighted,amountAt]
    rw [cells,ih,linear lane 81 n (pair (input p x) (input q y)) (fun k => amountAt p q k s)]

def extract (a i j : ℕ) := a / lane^(i+9*j) % lane

def product (p q : Slot) (i j : ℕ) : Slips → ℤ
  | [] => 0
  | (x,y,n)::s => n*(code Small.denom (Small.cost x i) p *
      code Small.denom (Small.cost y j) q) + product p q i j s

theorem product_eq (p q : Slot) {i j : ℕ} (hi : i ≤ 8) (s : Slips) :
    (amountAt p q (i+9*j) s : ℤ) = product p q i j s := by
  induction s with
  | nil => simp [amountAt,product]
  | cons a s ih =>
    rcases a with ⟨x,y,n⟩
    simp only [amountAt,product,pair,show (i+9*j)%9=i by omega,
      show (i+9*j)/9=j by omega,Nat.cast_add,Nat.cast_mul,input_eq,ih]

theorem exact_product (p q : Slot) {i j : ℕ} (hi : i ≤ 8) (hj : j ≤ 8)
    {s : Slips} (hs : width s ≤ maximum) :
    (extract (weighted p q s) i j : ℤ) = product p q i j s := by
  rw [extract,weighted_eq,get lane _ (by omega : i+9*j < 81),product_eq _ _ hi]
  intro k _
  exact lt_of_le_of_lt ((amount_le p q k s).trans (Nat.mul_le_mul_right _ hs)) (by decide)

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

