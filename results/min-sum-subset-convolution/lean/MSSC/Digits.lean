import Std

/-!
A candidate is a possible cut for a fixed output. The predicate can also
restrict a larger candidate type to the valid cuts. All costs are integers.
The two Boolean reports have a specified meaning, independent of how the
algorithm obtains them. In particular the report at a new bit concerns all
current minimizers, including any that joined through a tie.
-/

namespace MSSC

universe u

/-- A lower bound attained by a candidate satisfying the predicate. -/
def MinimumOn {α : Type u} (valid : α → Prop) (cost : α → Int) (m : Int) : Prop :=
  (∃ i, valid i ∧ cost i = m) ∧ ∀ i, valid i → m ≤ cost i

def IsDigit (z : Int) : Prop := 0 ≤ z ∧ z ≤ 1

/-- Appending one digit to each of two prefixes. -/
theorem oneBitMinimum {α : Type u} {valid : α → Prop}
    {f g e d : α → Int} {h b : Int}
    (old : MinimumOn valid (fun i => f i + g i) h)
    (left : ∀ i, valid i → IsDigit (e i))
    (right : ∀ i, valid i → IsDigit (d i))
    (best : MinimumOn (fun i => valid i ∧ f i + g i = h)
      (fun i => e i + d i) b) :
    MinimumOn valid (fun i => (2 * f i + e i) + (2 * g i + d i)) (2 * h + b) := by
  obtain ⟨⟨j, ⟨vj, hj⟩, bj⟩, optimal⟩ := best
  change f j + g j = h at hj
  change e j + d j = b at bj
  obtain ⟨_, ej⟩ := left j vj
  obtain ⟨_, dj⟩ := right j vj
  have upper : b ≤ 2 := by omega
  constructor
  · refine ⟨j, vj, ?_⟩
    change (2 * f j + e j) + (2 * g j + d j) = 2 * h + b
    omega
  · intro i vi
    change 2 * h + b ≤ (2 * f i + e i) + (2 * g i + d i)
    have lower : h ≤ f i + g i := old.2 i vi
    by_cases eq : f i + g i = h
    · have win : b ≤ e i + d i := optimal i ⟨vi, eq⟩
      omega
    · obtain ⟨ei, _⟩ := left i vi
      obtain ⟨di, _⟩ := right i vi
      omega

/-- A report is true exactly when the requested value occurs. -/
def Reports {α : Type u} (valid : α → Prop) (cost : α → Int)
    (value : Int) (flag : Bool) : Prop :=
  flag = true ↔ ∃ i, valid i ∧ cost i = value

def digitChoice (zeroSeen oneSeen : Bool) : Int :=
  if zeroSeen = true then 0 else if oneSeen = true then 1 else 2

/-- No test at 2 is needed when the set is nonempty. -/
theorem minimumFromFlags {α : Type u} {valid : α → Prop} {cost : α → Int}
    {zeroSeen oneSeen : Bool}
    (inhabited : ∃ i, valid i)
    (bounds : ∀ i, valid i → 0 ≤ cost i ∧ cost i ≤ 2)
    (zeroOk : Reports valid cost 0 zeroSeen)
    (oneOk : Reports valid cost 1 oneSeen) :
    MinimumOn valid cost (digitChoice zeroSeen oneSeen) := by
  unfold digitChoice
  by_cases hz : zeroSeen = true
  · rw [ite_eq_left hz]
    exact ⟨zeroOk.mp hz, fun i hi => (bounds i hi).1⟩
  · rw [ite_eq_right hz]
    have noZero : ∀ i, valid i → cost i ≠ 0 := by
      intro i hi eq
      exact hz (zeroOk.mpr ⟨i, hi, eq⟩)
    by_cases ho : oneSeen = true
    · rw [ite_eq_left ho]
      refine ⟨oneOk.mp ho, ?_⟩
      intro i hi
      have lo := (bounds i hi).1
      have nz := noZero i hi
      omega
    · rw [ite_eq_right ho]
      have allTwo : ∀ i, valid i → cost i = 2 := by
        intro i hi
        obtain ⟨lo, up⟩ := bounds i hi
        have nz := noZero i hi
        have ne : cost i ≠ 1 := fun eq => ho (oneOk.mpr ⟨i, hi, eq⟩)
        omega
      obtain ⟨j, hj⟩ := inhabited
      refine ⟨⟨j, hj, allTwo j hj⟩, ?_⟩
      intro i hi
      have eq := allTwo i hi
      omega

/-- Most significant digit first, with the empty prefix equal to zero. -/
def prefixValue {α : Type u} (bits : Nat → α → Int) : Nat → α → Int
  | 0, _ => 0
  | k + 1, i => 2 * prefixValue bits k i + bits k i

/-- The value reconstructed from two Boolean reports per round. -/
def trackedValue (zeros ones : Nat → Bool) : Nat → Int
  | 0 => 0
  | k + 1 => 2 * trackedValue zeros ones k + digitChoice (zeros k) (ones k)

def winners {α : Type u} (valid : α → Prop) (e d : Nat → α → Int)
    (zeros ones : Nat → Bool) (k : Nat) (i : α) : Prop :=
  valid i ∧ prefixValue e k i + prefixValue d k i = trackedValue zeros ones k

/-- The full specification of the two reports needed at round k. -/
def RoundCorrect {α : Type u} (valid : α → Prop) (e d : Nat → α → Int)
    (zeros ones : Nat → Bool) (k : Nat) : Prop :=
  Reports (winners valid e d zeros ones k) (fun i => e k i + d k i) 0 (zeros k) ∧
  Reports (winners valid e d zeros ones k) (fun i => e k i + d k i) 1 (ones k)

/-- Induction over the number of rounds uses only the first n reports. -/
theorem prefixMinimum {α : Type u} {valid : α → Prop}
    {e d : Nat → α → Int} {zeros ones : Nat → Bool} (n : Nat)
    (nonempty : ∃ i, valid i)
    (left : ∀ k, k < n → ∀ i, valid i → IsDigit (e k i))
    (right : ∀ k, k < n → ∀ i, valid i → IsDigit (d k i))
    (reports : ∀ k, k < n → RoundCorrect valid e d zeros ones k) :
    MinimumOn valid (fun i => prefixValue e n i + prefixValue d n i)
      (trackedValue zeros ones n) := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := nonempty
    change MinimumOn valid (fun _ => (0 : Int) + 0) 0
    exact ⟨⟨i, hi, rfl⟩, fun _ _ => Int.le_refl _⟩
  | succ k ih =>
    have prior := ih (fun j hj => left j (by omega))
      (fun j hj => right j (by omega)) (fun j hj => reports j (by omega))
    have live : ∃ i, winners valid e d zeros ones k i := prior.1
    have bounded : ∀ i, winners valid e d zeros ones k i →
        0 ≤ e k i + d k i ∧ e k i + d k i ≤ 2 := by
      intro i hi
      obtain ⟨lo₁, up₁⟩ := left k (by omega) i hi.1
      obtain ⟨lo₂, up₂⟩ := right k (by omega) i hi.1
      constructor <;> omega
    obtain ⟨zeroOk, oneOk⟩ := reports k (by omega)
    have best := minimumFromFlags live bounded zeroOk oneOk
    exact oneBitMinimum (f := prefixValue e k) (g := prefixValue d k)
      (e := e k) (d := d k) prior (left k (by omega)) (right k (by omega)) best

/-- If the supplied digits encode the shifted entries, subtracting twice
the shift gives the signed minimum. A typical shift is 2^β with n = β+1. -/
theorem signedMinimum {α : Type u} {valid : α → Prop} {f g : α → Int}
    {e d : Nat → α → Int} {zeros ones : Nat → Bool} (n : Nat) (shift : Int)
    (nonempty : ∃ i, valid i)
    (left : ∀ k, k < n → ∀ i, valid i → IsDigit (e k i))
    (right : ∀ k, k < n → ∀ i, valid i → IsDigit (d k i))
    (reports : ∀ k, k < n → RoundCorrect valid e d zeros ones k)
    (decodeLeft : ∀ i, valid i → prefixValue e n i = f i + shift)
    (decodeRight : ∀ i, valid i → prefixValue d n i = g i + shift) :
    MinimumOn valid (fun i => f i + g i) (trackedValue zeros ones n - 2 * shift) := by
  have result := prefixMinimum n nonempty left right reports
  obtain ⟨⟨j, hj, wins⟩, lower⟩ := result
  change prefixValue e n j + prefixValue d n j = trackedValue zeros ones n at wins
  constructor
  · have a := decodeLeft j hj
    have b := decodeRight j hj
    refine ⟨j, hj, ?_⟩
    change f j + g j = trackedValue zeros ones n - 2 * shift
    omega
  · intro i hi
    have a := decodeLeft i hi
    have b := decodeRight i hi
    have c : trackedValue zeros ones n ≤ prefixValue e n i + prefixValue d n i := lower i hi
    change trackedValue zeros ones n - 2 * shift ≤ f i + g i
    omega

/-- The first n bits alone determine the prefix. -/
theorem prefixCongr {α : Type u} {e d : Nat → α → Int} (n : Nat) (i : α)
    (same : ∀ k, k < n → e k i = d k i) :
    prefixValue e n i = prefixValue d n i := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have earlier := ih (fun j hj => same j (by omega))
    rw [prefixValue, prefixValue, earlier, same k (by omega)]

/-- Read a fixed-width integer from most to least significant bit. -/
def digitAt : Nat → Int → Nat → Int
  | 0, _, _ => 0
  | n + 1, v, k => if k = n then v % 2 else digitAt n (v / 2) k

theorem digitAtBound (n : Nat) (v : Int) (k : Nat) :
    IsDigit (digitAt n v k) := by
  induction n generalizing v with
  | zero =>
    change 0 ≤ (0 : Int) ∧ (0 : Int) ≤ 1
    decide
  | succ n ih =>
    rw [digitAt]
    split
    · change 0 ≤ v % 2 ∧ v % 2 ≤ 1
      constructor <;> omega
    · exact ih (v / 2)

def inputDigits {α : Type u} (n : Nat) (f : α → Int) (k : Nat) (i : α) : Int :=
  digitAt n (f i) k

theorem decodeDigits {α : Type u} (n : Nat) (f : α → Int) (i : α)
    (lo : 0 ≤ f i) (hi : f i < 2 ^ n) :
    prefixValue (inputDigits n f) n i = f i := by
  induction n generalizing f with
  | zero =>
    change f i < 1 at hi
    change 0 = f i
    omega
  | succ n ih =>
    rw [Int.pow_succ] at hi
    have earlier : prefixValue (inputDigits (n + 1) f) n i =
        prefixValue (inputDigits n (fun j => f j / 2)) n i := by
      apply prefixCongr
      intro k hk
      change digitAt (n + 1) (f i) k = digitAt n (f i / 2) k
      rw [digitAt, ite_eq_right (show k ≠ n by omega)]
    have half : prefixValue (inputDigits n (fun j => f j / 2)) n i = f i / 2 := by
      apply ih (fun j => f j / 2)
      · change 0 ≤ f i / 2
        omega
      · change f i / 2 < 2 ^ n
        omega
    rw [prefixValue, earlier, half]
    change 2 * (f i / 2) + digitAt (n + 1) (f i) n = f i
    rw [digitAt, ite_eq_left rfl]
    omega

def signedDigits {α : Type u} (β : Nat) (f : α → Int) : Nat → α → Int :=
  inputDigits (β + 1) (fun i => f i + 2 ^ β)

/-- For signed entries in the indicated half-open range the required
width is β+1 and decoding adds exactly the shift 2^β. -/
theorem decodeSigned {α : Type u} (β : Nat) (f : α → Int) (i : α)
    (rangeBound : -(2 ^ β) ≤ f i ∧ f i < 2 ^ β) :
    prefixValue (signedDigits β f) (β + 1) i = f i + 2 ^ β := by
  apply decodeDigits (β + 1) (fun j => f j + 2 ^ β) i
  · change 0 ≤ f i + 2 ^ β
    omega
  · change f i + 2 ^ β < 2 ^ (β + 1)
    rw [Int.pow_succ]
    omega

/-- Signed recovery using only valid input bounds, a nonempty domain,
and the correctness of the two reports for each of β+1 rounds. -/
theorem boundedSignedMinimum {α : Type u} {valid : α → Prop} {f g : α → Int}
    {zeros ones : Nat → Bool} (β : Nat)
    (nonempty : ∃ i, valid i)
    (left : ∀ i, valid i → -(2 ^ β) ≤ f i ∧ f i < 2 ^ β)
    (right : ∀ i, valid i → -(2 ^ β) ≤ g i ∧ g i < 2 ^ β)
    (reports : ∀ k, k < β + 1 →
      RoundCorrect valid (signedDigits β f) (signedDigits β g) zeros ones k) :
    MinimumOn valid (fun i => f i + g i)
      (trackedValue zeros ones (β + 1) - 2 ^ (β + 1)) := by
  have result := signedMinimum (valid := valid) (f := f) (g := g)
    (e := signedDigits β f) (d := signedDigits β g) (zeros := zeros) (ones := ones)
    (β + 1) (2 ^ β) nonempty
    (fun k _ i _ => digitAtBound (β + 1) (f i + 2 ^ β) k)
    (fun k _ i _ => digitAtBound (β + 1) (g i + 2 ^ β) k)
    reports
    (fun i hi => decodeSigned β f i (left i hi))
    (fun i hi => decodeSigned β g i (right i hi))
  have twice : (2 : Int) ^ (β + 1) = 2 * 2 ^ β := by
    rw [Int.pow_succ, Int.mul_comm]
  rw [twice]
  exact result

end MSSC
