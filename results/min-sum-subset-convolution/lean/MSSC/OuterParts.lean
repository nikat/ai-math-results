import MSSC.Families
import MSSC.TypeIndex

/-!
Reserve a prescribed ordinary region and a repeated mixed region. The
remaining colours give the other ordinary region. Either the prefix or
the suffix can be prescribed. The number of blocks can be chosen freely
up to the minimum of the three available colour capacities.
-/
namespace MSSC.Covering

theorem fine_count (B : Shape) (b : Nat) (i : Tint) :
    (fine B b).flatten.count i = b * B.flatten.count i := by
  rw [fine_flat, coarse, List.count_flatten, List.map_replicate, List.sum_replicate_nat]

def OuterFits (q U : List Tint) (B : Shape) (b : Nat) : Prop :=
  ∀ i : Tint, U.count i + b * B.flatten.count i ≤ q.count i

instance (q U : List Tint) (B : Shape) (b : Nat) : Decidable (OuterFits q U B b) := by
  unfold OuterFits
  infer_instance

def regionWord (n : Tint → Nat) : List Tint :=
  List.replicate (n 0) 0 ++ List.replicate (n 1) 1 ++ List.replicate (n 2) 2

theorem regionWord_count (n : Tint → Nat) (i : Tint) : (regionWord n).count i = n i := by
  have three : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases three with rfl|rfl|rfl <;> simp [regionWord, List.count_replicate]

/-- Count differences are computed directly, without constructing the mixed word. -/
def remainder (q U : List Tint) (B : Shape) (b : Nat) : List Tint :=
  regionWord fun i => q.count i - U.count i - b * B.flatten.count i

theorem remainder_count (q U : List Tint) (B : Shape) (b : Nat) (i : Tint) :
    (remainder q U B b).count i = q.count i - U.count i - b * B.flatten.count i :=
  regionWord_count _ i

theorem remainder_canonical (q U : List Tint) (B : Shape) (b : Nat) :
    canonical (remainder q U B b) = remainder q U B b := by
  rw [canonical, remainder_count, remainder_count, remainder_count]
  rfl

variable {q U V : List Tint} {B : Shape} {b : Nat}

theorem outer_perm_iff (q U V : List Tint) (B : Shape) (b : Nat) :
    q.Perm (U :: V :: fine B b).flatten ↔
      ∀ i : Tint, q.count i = U.count i + V.count i + b * B.flatten.count i := by
  simp only [List.perm_iff_count, List.flatten_cons, List.count_append, fine_count, Nat.add_assoc]

theorem remainder_perm (h : OuterFits q U B b) :
    q.Perm (U :: remainder q U B b :: fine B b).flatten := by
  apply (outer_perm_iff ..).mpr
  intro i
  rw [remainder_count]
  have := h i
  omega

/-- In the paper the ordinary suffix is rounded down, so the remainder is the prefix. -/
theorem remainder_prefix_perm (h : OuterFits q U B b) :
    q.Perm (remainder q U B b :: U :: fine B b).flatten :=
  (remainder_perm h).trans (List.perm_append_comm_assoc ..)

theorem remainder_length (h : OuterFits q U B b) :
    (remainder q U B b).length = q.length - U.length - b * B.flatten.length := by
  have eq := (remainder_perm h).length_eq
  simp only [List.flatten_cons, List.length_append, fine_flat, coarse_length] at eq
  omega

theorem remainder_unique (h : q.Perm (U :: V :: fine B b).flatten) :
    V.Perm (remainder q U B b) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [remainder_count, (outer_perm_iff ..).mp h i]
  omega

theorem outerFits_iff (q U : List Tint) (B : Shape) (b : Nat) :
    OuterFits q U B b ↔ ∃ V : List Tint, q.Perm (U :: V :: fine B b).flatten := by
  constructor
  · intro h
    exact ⟨_, remainder_perm h⟩
  · rintro ⟨V,h⟩ i
    rw [(outer_perm_iff ..).mp h i]
    omega

theorem outerRegions_iff (q : List Tint) (B : Shape) (b : Nat) :
    (∃ U V : List Tint, q.Perm (U :: V :: fine B b).flatten) ↔
      ∀ i : Tint, b * B.flatten.count i ≤ q.count i := by
  constructor
  · rintro ⟨U,V,h⟩ i
    rw [(outer_perm_iff ..).mp h i]
    omega
  · intro h
    refine ⟨[], (outerFits_iff ..).mp ?_⟩
    intro i
    simpa using h i

/-- The target ordinary suffix has counts s i / d and the target number
of blocks is t / d, with a common denominator. Rounding both down leaves
all counts available for the outer prefix nonnegative. -/
theorem roundedOuterFits {s : Tint → Nat} {d t : Nat} (hd : 0 < d)
    (cap : ∀ i : Tint, s i + t * B.flatten.count i ≤ d * q.count i) :
    OuterFits q (regionWord fun i => s i / d) B (t / d) := by
  intro i
  rw [regionWord_count]
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_div_le _ _)
    (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _))) (cap i)

/-- After the two floors, each prefix count increases by strictly less
than one plus the corresponding count in a single block. Both bounds
are expressed in units of the common denominator. -/
theorem roundedPrefix_bound {s : Tint → Nat} {d t : Nat} (hd : 0 < d)
    (cap : ∀ i : Tint, s i + t * B.flatten.count i ≤ d * q.count i) (i : Tint) :
    let U := remainder q (regionWord fun j => s j / d) B (t / d)
    let target := d * q.count i - (s i + t * B.flatten.count i)
    target ≤ d * U.count i ∧ d * U.count i < target + d * (B.flatten.count i + 1) := by
  have h := remainder_prefix_perm (roundedOuterFits hd cap)
  have total := congrArg (d * ·) ((outer_perm_iff ..).mp h i)
  rw [regionWord_count, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at total
  have blocks := congrArg (· * B.flatten.count i) (Nat.div_add_mod t d)
  simp only [Nat.add_mul] at blocks
  have less := Nat.mul_le_mul_right (B.flatten.count i) (Nat.le_of_lt (Nat.mod_lt t hd))
  have := Nat.div_add_mod (s i) d
  have := Nat.mod_lt (s i) hd
  have := cap i
  dsimp only
  rw [Nat.mul_succ]
  omega

private def colourLimit (q U : List Tint) (B : Shape) (i : Tint) : Nat :=
  if B.flatten.count i = 0 then q.length else (q.count i - U.count i) / B.flatten.count i

/-- Largest feasible number of nonempty blocks when U fits.
An empty block consumes no colours. In that case this returns q.length
and all larger multiplicities are feasible as well. -/
def maxBlocks (q U : List Tint) (B : Shape) : Nat :=
  let c := colourLimit q U B
  min q.length (min (c 0) (min (c 1) (c 2)))

private theorem le_colourLimit (i : Tint) (len : b ≤ q.length) (h : U.count i ≤ q.count i) :
    b ≤ colourLimit q U B i ↔ U.count i + b * B.flatten.count i ≤ q.count i := by
  unfold colourLimit
  split
  · rename_i zero
    simp [zero, len, h]
  · rename_i nonzero
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nonzero), Nat.le_sub_iff_add_le h,
      Nat.add_comm]

theorem le_maxBlocks_iff (hU : ∀ i : Tint, U.count i ≤ q.count i) :
    b ≤ maxBlocks q U B ↔ b ≤ q.length ∧ OuterFits q U B b := by
  simp only [maxBlocks, Nat.le_min]
  constructor
  · rintro ⟨len,h0,h1,h2⟩
    refine ⟨len,fun i => (le_colourLimit i len (hU i)).mp ?_⟩
    have three : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases three with rfl|rfl|rfl <;> assumption
  · rintro ⟨len,h⟩
    have le (i : Tint) := (le_colourLimit i len (hU i)).mpr (h i)
    exact ⟨len,le 0,le 1,le 2⟩

theorem maxBlocks_fits (hU : ∀ i : Tint, U.count i ≤ q.count i) (B : Shape) :
    OuterFits q U B (maxBlocks q U B) :=
  ((le_maxBlocks_iff hU).mp (Nat.le_refl _)).2

theorem outerFits_iff_le_maxBlocks (hU : ∀ i : Tint, U.count i ≤ q.count i)
    (hB : B.flatten ≠ []) : OuterFits q U B b ↔ b ≤ maxBlocks q U B := by
  rw [le_maxBlocks_iff hU]
  refine ⟨fun h => ⟨?_,h⟩, And.right⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hB
  have lower := Nat.le_mul_of_pos_right b (List.count_pos_iff.mpr hi)
  have upper : q.count i ≤ q.length := List.count_le_length
  have := h i
  omega

theorem outerFits_empty (hU : ∀ i : Tint, U.count i ≤ q.count i)
    (hB : B.flatten = []) (b : Nat) : OuterFits q U B b := by
  intro i
  simpa [hB] using hU i

#guard maxBlocks [2,1,0,1,0,1,0] [0] [[1],[0]] == 2
#guard remainder [2,1,0,1,0,1,0] [0] [[1],[0]] 2 == [1,2]
#guard OuterFits [2,1,0,1,0,1,0] [0] [[1],[0]] 2
#guard ¬ OuterFits [2,1,0,1,0,1,0] [0] [[1],[0]] 3
#guard OuterFits [] [] [[]] 100

end MSSC.Covering
