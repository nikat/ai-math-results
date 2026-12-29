import ClockSpectra.PeriodTableCore

/-! Translation by thirds and finite charts for a faithful shift action. -/
namespace ClockSpectra.PeriodTable
open Same Profile

structure ShiftChart (P : Rules) where
  Tq : Int → Act
  Tq_zero : Tq 0 = id
  Tq_add : ∀ i j, Tq i ⋆ Tq j = Tq (i+j)
  Tq_faithful : ∀ {i}, Tq i = id → i = 0
  d : Nat
  deep : 2 ≤ d
  out : Fin 3 → Block d → Block d
  offset : Fin 3 → Block d → Int
  spec : ∀ i x p, op P true (P i) (put x p) = put (out i x) (Tq (offset i x) p)

def Chart.lift {P : Rules} (C : Chart P) : ShiftChart P :=
  ⟨T,T_zero,T_add,T_faithful,C.d,C.deep,C.out,C.offset,C.spec⟩

def carry3 (i : Int) (x : Bool) : Int := (i+3*x.toNat-3*(x ^^ digit i).toNat)/2

def T3 (i : Int) (p : Mask) : Mask
  | 0 => p 0 ^^ digit i
  | j+1 => T3 (carry3 i (p 0)) (shift p) j

theorem T3_step (i : Int) (x : Bool) (p : Mask) :
    T3 i (prepend x p) = prepend (x ^^ digit i)
      (T3 ((i+3*x.toNat-3*(x ^^ digit i).toNat)/2) p) := by
  funext n;cases n <;> rfl

theorem digit3 (i : Int) : digit (3*i) = digit i := by
  unfold digit
  by_cases h : i%2=1 <;> simp [h] <;> omega

theorem carry_three (i : Int) (x : Bool) : carry3 (3*i) x = 3 * carry i x := by
  rw [carry3,digit3]
  cases x <;> by_cases h : i%2 = 1 <;> simp [digit,h,carry] <;> omega

theorem T3_three (i : Int) : T3 (3*i) = T i := by
  funext p j
  induction j generalizing p i with
  | zero => simp [T3,T,digit3]
  | succ j ih => rw [T3,T,carry_three,ih]

@[simp] theorem T3_zero : T3 0 = id := (T3_three 0).trans T_zero

private theorem digits (i j : Int) : digit (i+j) = (digit i ^^ digit j) := by
  unfold digit
  by_cases h : i%2 = 1 <;> by_cases k : j%2 = 1 <;> simp [h,k] <;> omega

theorem carry3_add (i j : Int) (x : Bool) :
    carry3 (i+j) x = carry3 i x + carry3 j (x ^^ digit i) := by
  simp only [carry3,digits]
  cases x <;> by_cases h : i%2 = 1 <;> by_cases k : j%2 = 1 <;>
    simp [digit,h,k] <;> omega

@[simp] theorem T3_add (i j : Int) : T3 i ⋆ T3 j = T3 (i+j) := by
  funext p n
  change T3 j (T3 i p) n = _
  induction n generalizing p i j with
  | zero => simp [T3,digits]
  | succ n ih =>
    have he : shift (T3 i p) = T3 (carry3 i (p 0)) (shift p) := by funext k;rfl
    rw [T3,he,ih,show T3 i p 0 = (p 0 ^^ digit i) from rfl,T3,carry3_add]

theorem T3_faithful {i : Int} (he : T3 i = id) : i = 0 := by
  apply T_faithful
  rw [← T3_three,show 3*i = i+i+i by omega,← T3_add,← T3_add,he]
  rfl
end ClockSpectra.PeriodTable
