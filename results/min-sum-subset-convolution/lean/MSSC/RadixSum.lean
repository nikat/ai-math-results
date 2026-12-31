import MSSC.UnionProduct

/-! Pack a pair sum into the digits of a nonnegative integer. Each
coefficient counts at most 4^n address pairs. Division by the radix
therefore removes the constant term exactly, with no carry. -/
namespace MSSC.RAM.Flow.Radix
open Suffix
variable {n : Nat}

def radix (n : Nat) : Int := 2^(2*n+1)

def digit (n k : Nat) (z : Int) : Int := (z / radix n ^ k) % radix n

theorem radix_pos (n : Nat) : 0 < radix n := Int.pow_pos (by decide)

private theorem sum_bounds (f : Mask.Addr n → Int) (M : Int)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ Mask.addressSum n f ∧ Mask.addressSum n f ≤ 2^n*M := by
  induction n with
  | zero => simpa [Mask.addressSum] using h .nil
  | succ n ih =>
    have lo := ih (fun a => f (.cons false a)) (fun a => h _)
    have hi := ih (fun a => f (.cons true a)) (fun a => h _)
    rw [Mask.addressSum,Int.pow_succ,Int.mul_right_comm]
    omega

private theorem sum_presence (f : Mask.Addr n → Int) (h : ∀ a, 0 ≤ f a) :
    0 ≤ Mask.addressSum n f ∧ (0 < Mask.addressSum n f ↔ ∃ a, 0 < f a) := by
  induction n with
  | zero =>
    refine ⟨h .nil,fun pos => ⟨.nil,pos⟩,?_⟩
    rintro ⟨a,ha⟩
    cases a
    exact ha
  | succ n ih =>
    obtain ⟨l,le⟩ := ih (fun a => f (.cons false a)) (fun a => h _)
    obtain ⟨r,re⟩ := ih (fun a => f (.cons true a)) (fun a => h _)
    rw [Mask.addressSum]
    refine ⟨Int.add_nonneg l r,?_,?_⟩
    · intro pos
      by_cases left : 0 < Mask.addressSum n (fun a => f (.cons false a))
      · obtain ⟨a,ha⟩ := le.mp left
        exact ⟨.cons false a,ha⟩
      · obtain ⟨a,ha⟩ := re.mp (by omega)
        exact ⟨.cons true a,ha⟩
    · rintro ⟨a,ha⟩
      cases a with
      | cons b a =>
        cases b with
        | false => have := le.mpr ⟨a,ha⟩; omega
        | true => have := re.mpr ⟨a,ha⟩; omega

def pairCount (ok : Mask.Addr n → Mask.Addr n → Bool) : Int :=
  Mask.addressSum n fun a => Mask.addressSum n fun b => if ok a b then 1 else 0

theorem pairCount_bound (ok : Mask.Addr n → Mask.Addr n → Bool) :
    0 ≤ pairCount ok ∧ pairCount ok < radix n := by
  have h := sum_bounds (n:=n) (fun a => Mask.addressSum n fun b =>
    if ok a b then 1 else 0) (2^n*1) (fun a =>
      sum_bounds _ 1 (fun b => by split <;> decide))
  have lt : (2:Int)^n*(2^n*1) < radix n := by
    rw [radix,Nat.two_mul,Int.pow_succ,Int.pow_add,Int.mul_one]
    have pos : (0 : Int) < 2^n*2^n := Int.mul_pos (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
    omega
  exact ⟨h.1,Int.lt_of_le_of_lt h.2 lt⟩

theorem pairCount_pos (ok : Mask.Addr n → Mask.Addr n → Bool) :
    0 < pairCount ok ↔ ∃ a b, ok a b = true := by
  have row (a : Mask.Addr n) := sum_presence
    (fun b => if ok a b then 1 else 0) (fun _ => by split <;> decide)
  rw [pairCount,(sum_presence _ (fun a => (row a).1)).2]
  simp only [fun a => (row a).2]
  have test (v : Bool) : 0 < (if v then (1:Int) else 0) ↔ v = true := by cases v <;> decide
  simp only [test]

def packed (e : Mask.Addr n → Mask.Addr n → Nat) (ok : Mask.Addr n → Mask.Addr n → Bool) : Int :=
  Mask.addressSum n fun a => Mask.addressSum n fun b =>
    if ok a b then radix n ^ e a b else 0

private theorem peel_term (R : Int) (j : Nat) (u : Bool) :
    (if u && decide (j = 0) then (1:Int) else 0) +
      R * (if u && decide (0 < j) then R^(j-1) else 0) =
    if u then R^j else 0 := by
  cases u <;> cases j <;> simp [Int.pow_succ,Int.mul_comm]

theorem packed_divmod (e : Mask.Addr n → Mask.Addr n → Nat)
    (ok : Mask.Addr n → Mask.Addr n → Bool) :
    packed e ok / radix n =
      packed (fun a b => e a b - 1) (fun a b => ok a b && decide (0 < e a b)) ∧
    packed e ok % radix n = pairCount (fun a b => ok a b && decide (e a b = 0)) := by
  apply (Int.ediv_emod_unique (radix_pos n)).mpr
  refine ⟨?_,pairCount_bound _⟩
  simp only [packed,pairCount,← sum_left,← sum_add,peel_term]

theorem digit_packed (k : Nat) (e : Mask.Addr n → Mask.Addr n → Nat)
    (ok : Mask.Addr n → Mask.Addr n → Bool) :
    digit n k (packed e ok) = pairCount (fun a b => ok a b && decide (e a b = k)) := by
  induction k generalizing e ok with
  | zero =>
    rw [digit,Int.pow_zero,Int.ediv_one]
    exact (packed_divmod e ok).2
  | succ k ih =>
    have step (z : Int) : digit n (k+1) z = digit n k (z / radix n) := by
      rw [digit,digit,Int.pow_succ,Int.mul_comm _ (radix n),
        Int.ediv_ediv_of_nonneg (Int.le_of_lt (radix_pos n))]
    rw [step,(packed_divmod e ok).1,ih]
    apply congrArg pairCount
    funext a b
    rw [Bool.eq_iff_iff]
    cases h : ok a b <;> simp <;> omega

theorem digit_pair (k : Nat) (e : Mask.Addr n → Mask.Addr n → Nat)
    (ok : Mask.Addr n → Mask.Addr n → Bool) :
    let z := Mask.addressSum n fun a => Mask.addressSum n fun b =>
      if ok a b then radix n ^ e a b else 0
    0 < digit n k z ↔ ∃ a b, ok a b = true ∧ e a b = k := by
  change 0 < digit n k (packed e ok) ↔ _
  rw [digit_packed,pairCount_pos]
  simp only [Bool.and_eq_true,decide_eq_true_eq]

end MSSC.RAM.Flow.Radix
