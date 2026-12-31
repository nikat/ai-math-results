import HeapBounds.LowerQuota

/-!
# Ordinary fifteen-key fills

We compute the code of the observed MR comparison path and its conditional
distribution under the elementary uniform rank splits. The final construction
of a Ready inventory states separately what is needed of the ambient sample,
namely the deterministic pair census and resampling on two distinct slots.
-/

namespace HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Seven Filter Finset
noncomputable section

/-- Retain only the marks of a seven. In particular, the actual order of
the two triple roots under an undirected mark is still unobserved. -/
structure Marks where
  directed : Bool
  fst : Bool
  snd : Bool

def marks (t : Block) : Marks := ⟨t.known,t.first.known,t.other.known⟩

def Marks.index (a : Marks) : ℕ :=
  if a.directed then a.snd.toNat else 2 + a.fst.toNat + a.snd.toNat

theorem index_marks (t : Block) : (marks t).index = kind t := rfl

/-- The highest visited node whose original key loses to the free key.
The fourth alternative means that even the winning leaf beats the key. -/
inductive Rise
  | seven | three | leaf | none

/-- The chosen seven, the chosen triple in it, and the ascent outcome. -/
structure Path where
  left : Bool
  first : Bool
  rise : Rise

/-- MR compares on the way back up, stopping at the first lost test. -/
def ascent (x root : ℕ) (w : Triple) : Rise :=
  let takeFirst := w.known || decide (w.first > w.other)
  let hi := if takeFirst then w.first else w.other
  if x > hi then
    if x > w.root then
      if x > root then .seven else .three
    else .leaf
  else .none

def observe (x : ℕ) (a b : Block) : Path :=
  let left := decide (a.root > b.root)
  let t := if left then a else b
  let first := t.known || decide (t.first.root > t.other.root)
  let w := if first then t.first else t.other
  ⟨left,first,ascent x t.root w⟩

/-- Update the ascending path. An undirected triple has unknown leaf
direction. The old sibling triple contributes its unmodified mark d. -/
def newSeven (d : ℕ) : Rise → ℕ
  | .seven | .three => d
  | .leaf => 3+d
  | .none => 2+d

def record (d j : ℕ) (e : Rise) : ℕ :=
  match e with
  | .seven => dCode (newSeven d e) j
  | _ => uCode (newSeven d e) j

def other (a : Marks) (first : Bool) : ℕ :=
  if first then a.snd.toNat else a.fst.toNat

def code (a b : Marks) (p : Path) : ℕ :=
  let w := if p.left then a else b
  let u := if p.left then b else a
  record (other w p.first) u.index p.rise

/-- Check the new mark against the actual seven-key descent. In the high
case the seven retains its old root and the fictitious vacant fill would
put x there. This difference leaves the two direction bits unchanged. -/
theorem ascent_kind (x root : ℕ) (w u : Triple) :
    newSeven u.known.toNat (ascent x root w) = kind (descend x w u) := by
  unfold ascent descend
  dsimp only
  split_ifs <;> rfl

/-- The new parent keeps its direction precisely if the ascent succeeds
all the way to the root of the winning seven. -/
def parent (x : ℕ) (w u : Block) : ℕ :=
  let first := w.known || decide (w.first.root > w.other.root)
  let a := if first then w.first else w.other
  let b := if first then w.other else w.first
  let t := descend x a b
  if t.known && decide (x > w.root) then dCode (kind t) (kind u)
  else uCode (kind t) (kind u)

private theorem record_descend (x root j : ℕ) (w u : Triple) :
    record u.known.toNat j (ascent x root w) =
      if (descend x w u).known && decide (x > root) then
        dCode (kind (descend x w u)) j else uCode (kind (descend x w u)) j := by
  rw [← ascent_kind x root]
  unfold ascent descend
  dsimp only
  split <;> split
  all_goals split
  all_goals try split
  all_goals simp_all [record]

theorem observed_code (x : ℕ) (a b : Block) :
    code (marks a) (marks b) (observe x a b) =
      if a.root > b.root then parent x a b else parent x b a := by
  by_cases h : a.root > b.root
  · simp only [observe,code,decide_eq_true h,ite_true,parent,other,marks]
    split <;> exact record_descend _ _ _ _ _
  · simp only [observe,code,decide_eq_false h,Bool.false_eq_true,ite_false,
      ite_eq_right h,parent,other,marks]
    split <;> exact record_descend _ _ _ _ _

/-- An incoming key among n old keys has one highest slot. -/
def rankSplit (n : ℕ) (top rest : ℝ) : ℝ :=
  (∑ i : Fin (n+1), if i = 0 then top else rest) / ((n : ℝ) + 1)

theorem rankSplit_eq (n : ℕ) (top rest : ℝ) :
    rankSplit n top rest = (top + (n : ℝ)*rest) / ((n : ℝ) + 1) := by
  have e (i : Fin (n+1)) : (if i = 0 then top else rest) =
      (if i = 0 then top-rest else 0) + rest := by
    split <;> ring
  simp only [rankSplit,e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- Each lower split is taken only after a loss at the preceding level.
Deleting the winning root and restricting to that child leaves respectively
six and two old keys below the root. -/
def climb (f : Rise → ℝ) : ℝ :=
  rankSplit 14 (f .seven) (rankSplit 6 (f .three) (rankSplit 2 (f .leaf) (f .none)))

theorem climb_law (f : Rise → ℝ) :
    climb f = (f .seven + 2*f .three + 4*f .leaf + 8*f .none)/15 := by
  simp only [climb,rankSplit_eq]
  push_cast
  ring

/-! A direct check of the rank splits by counting interleavings.

Fix the orientation of both wins and fix internal orders of the untouched
seven, the untouched triple, and the two leaves. In the descending order
of fourteen keys the winning seven root has position 0. Write b,c for the
positions of the winning triple root and its higher leaf. Then 1 ≤ b ≤ 8
and b < c ≤ 12. The five positions of the winning seven below b consist
of the two leaves and the untouched triple. If k of the latter precede c,
choose their k places in the gap and the other 4-k places of the seven
below c. Any of these last places can hold the lower leaf. The remaining
positions belong to the untouched seven. The free key has respectively
1, b, c-b and 14-c positions in the four ascent cases. -/

def interleavings (b c : ℕ) : ℕ :=
  ((List.range 4).map fun k =>
    (c-b-1).choose k * (13-c).choose (4-k) * (4-k)).sum

def insertionCount (slots : ℕ → ℕ → ℕ) : ℕ :=
  ((List.range 8).map fun i =>
    ((List.range (11-i)).map fun j =>
      interleavings (i+1) (i+j+2) * slots (i+1) (i+j+2)).sum).sum

set_option maxHeartbeats 4000000 in
theorem insertion_counts :
    insertionCount (fun _ _ => 1) = 17160 ∧
    insertionCount (fun b _ => b) = 34320 ∧
    insertionCount (fun b c => c-b) = 68640 ∧
    insertionCount (fun _ c => 14-c) = 137280 ∧
    15 * Nat.choose 13 6 * Nat.choose 5 2 = 257400 := by
  decide +kernel

theorem interleaving_average (f : Rise → ℝ) :
    ((insertionCount (fun _ _ => 1) : ℝ)*f .seven +
     (insertionCount (fun b _ => b) : ℝ)*f .three +
     (insertionCount (fun b c => c-b) : ℝ)*f .leaf +
     (insertionCount (fun _ c => 14-c) : ℝ)*f .none) /
    ((15 * Nat.choose 13 6 * Nat.choose 5 2 : ℕ) : ℝ) = climb f := by
  obtain ⟨a,b,c,d,e⟩ := insertion_counts
  rw [a,b,c,d,e,climb_law]
  push_cast
  ring

theorem slot_law (d j : ℕ) (Z : ℕ → ℝ) :
    climb (fun e => Z (record d j e)) = slotRate Z d j := by
  rw [climb_law]
  rfl

/-- A known comparison fixes the winning triple. Otherwise the two
triples of three keys each have equal winning probabilities. -/
def direction (a : Marks) (F : Bool → ℝ) : ℝ :=
  if a.directed then F true else (F true + F false)/2

theorem oriented_law (a : Marks) (j : ℕ) (Z : ℕ → ℝ) :
    direction a (fun first => climb (fun e => Z (record (other a first) j e))) =
      orientedRate Z a.index j := by
  simp only [slot_law]
  rcases a with ⟨d,f,s⟩
  cases d <;> cases f <;> cases s <;>
    norm_num [direction,other,orientedRate,Marks.index]
  ring

def trial (a b : Marks) (f : Path → ℝ) : ℝ :=
  (direction a (fun q => climb fun e => f ⟨true,q,e⟩) +
   direction b (fun q => climb fun e => f ⟨false,q,e⟩))/2

/-- This holds for every statistic of the output code, in particular the
constant one and the indicators of codes 13 and 18. -/
theorem pair_law (a b : Marks) (Z : ℕ → ℝ) :
    trial a b (fun p => Z (code a b p)) = pairRate Z a.index b.index := by
  simp only [trial,code,ite_true,Bool.false_eq_true,ite_false,oriented_law,pairRate]

def centred (Z : ℕ → ℝ) (a b : Marks) (p : Path) : ℝ :=
  32 * (Z (code a b p) - pairRate Z a.index b.index)

private theorem climb_shift (F : Rise → ℝ) (z : ℝ) :
    climb (fun e => 32 * (F e - z)) = 32 * (climb F - z) := by
  rw [climb_law,climb_law]
  ring

private theorem dir_shift (a : Marks) (F : Bool → ℝ) (z : ℝ) :
    direction a (fun e => 32 * (F e - z)) = 32 * (direction a F - z) := by
  unfold direction
  split <;> ring

theorem centred_zero (a b : Marks) (Z : ℕ → ℝ) :
    trial a b (centred Z a b) = 0 := by
  have eq := pair_law a b Z
  unfold trial at eq
  simp only [trial,centred,climb_shift,dir_shift]
  linarith

def UnitTest (Z : ℕ → ℝ) := ∀ j, 0 ≤ Z j ∧ Z j ≤ 1

theorem pair_bounds {Z : ℕ → ℝ} (h : UnitTest Z) (i j : ℕ) :
    0 ≤ pairRate Z i j ∧ pairRate Z i j ≤ 1 := by
  have hs (d j : ℕ) : 0 ≤ slotRate Z d j ∧ slotRate Z d j ≤ 1 := by
    have a := h (dCode d j)
    have b := h (uCode d j)
    have c := h (uCode (3+d) j)
    have e := h (uCode (2+d) j)
    unfold slotRate
    constructor <;> linarith
  have ho (i j : ℕ) : 0 ≤ orientedRate Z i j ∧ orientedRate Z i j ≤ 1 := by
    have u := hs 0 j
    have v := hs 1 j
    unfold orientedRate
    split_ifs <;> constructor <;> linarith
  have a := ho i j
  have b := ho j i
  unfold pairRate
  constructor <;> linarith

theorem centred_bound {Z : ℕ → ℝ} (h : UnitTest Z) (a b : Marks) (p : Path) :
    |centred Z a b p| ≤ 32 := by
  have v := h (code a b p)
  have w := pair_bounds h a.index b.index
  rw [centred,abs_le]
  constructor <;> linarith

/-! ## From the local calculation to the inventory

Rows consist of a free key and two seven-key blocks, in the ambient rank
assignment. Empty rows account for inactive slots. Pairs crossing the
boundary between runs can be included separately as bounded remainders.
-/

structure Row where
  x : ℕ
  a : Block
  b : Block

abbrev Rows := ∀ k : ℕ, Fin (2^k) → Sample k → Option Row

abbrev Test := Marks → Marks → Path → ℝ

def read (rows : Rows) (f : Test) (k : ℕ) (i : Fin (2^k)) (s : Sample k) : ℝ :=
  match rows k i s with
  | none => 0
  | some r => f (marks r.a) (marks r.b) (observe r.x r.a r.b)

def resample (f : Test) : Test := fun a b _ => trial a b (f a b)

def atType (F : ℕ → ℕ → ℝ) : Test := fun a b _ => F a.index b.index

/-- Deterministic run totals for the six nonheld classes. -/
def Census (rows : Rows) : Prop :=
  ∀ᶠ k in atTop, ∀ (s : Sample k) (F : ℕ → ℕ → ℝ),
    (∑ i, read rows (atType F) k i s) =
      F 0 3 * take03 k s + F 0 0 * same 0 k s + F 1 1 * same 1 k s +
      F 2 2 * ((same 2 k s - held k s : ℕ) : ℝ) +
      F 3 3 * same 3 k s + F 4 4 * same 4 k s

/-- Local rank splitting remains valid when a second distinct slot's
observable marks and comparison path are held fixed. This hypothesis
concerns arbitrary tests of the paths before converting them to codes. -/
def Fresh (rows : Rows) : Prop :=
  (∀ k (i j : Fin (2^k)), i ≠ j → ∀ (f g : Test),
    (∑ s, read rows f k i s * read rows g k j s) =
      ∑ s, read rows (resample f) k i s * read rows g k j s) ∧
  ∀ k i f, (∑ s, read rows f k i s) = ∑ s, read rows (resample f) k i s

def noise (rows : Rows) (fresh : Fresh rows) (Z : ℕ → ℝ) (h : UnitTest Z) : Noise where
  term := read rows (centred Z)
  bound := 32
  bounded := by
    intro k i s
    unfold read
    split
    · norm_num
    · exact centred_bound h _ _ _
  centered k i := by
    unfold avg
    rw [fresh.2]
    have zero (s : Sample k) : read rows (resample (centred Z)) k i s = 0 := by
      unfold read
      split
      · rfl
      · exact centred_zero _ _ _
    simp [zero]
  off := by
    intro k i j ne
    unfold avg
    rw [fresh.1 k i j ne]
    have zero (s : Sample k) : read rows (resample (centred Z)) k i s = 0 := by
      unfold read
      split
      · rfl
      · exact centred_zero _ _ _
    simp [zero]

def value15 (rows : Rows) (Z : ℕ → ℝ) : Count := fun k s =>
  (∑ i, 32 * read rows (fun a b p => Z (code a b p)) k i s) / (2 : ℝ)^k

theorem predict (rows : Rows) (census : Census rows) (Z : ℕ → ℝ) :
    ∀ᶠ k in atTop, ∀ s : Sample k,
      (∑ i, 32 * read rows (atType (pairRate Z)) k i s) / (2 : ℝ)^k =
        predicted15 Z k s := by
  filter_upwards [census] with k hk
  intro s
  rw [← mul_sum,hk]
  unfold predicted15 norm units
  ring

theorem reconcile (rows : Rows) (census : Census rows) (fresh : Fresh rows)
    (Z : ℕ → ℝ) (h : UnitTest Z) :
    ∀ᶠ k in atTop, ∀ s : Sample k,
      value15 rows Z k s = predicted15 Z k s + (noise rows fresh Z h).value k s := by
  filter_upwards [predict rows census Z] with k hk
  intro s
  rw [← hk,Noise.value,← add_div,← sum_add_distrib,value15]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [noise,read]
  split
  · ring
  · simp only [centred,atType]
    ring

/-- Test statistics for all ready blocks and the two priority codes. -/
theorem ready_probabilities (a b : Marks) :
    trial a b (fun _ => 1) = 1 ∧
    trial a b (fun p => hit 13 (code a b p)) = pairRate (hit 13) a.index b.index ∧
    trial a b (fun p => hit 18 (code a b p)) = pairRate (hit 18) a.index b.index := by
  refine ⟨?_,pair_law a b _,pair_law a b _⟩
  norm_num [trial,direction,climb_law]

/-- Conditional hit probabilities in the order 03, 00, 11, 22, 33, 44.
The 22 entry applies only to a spill beyond the held quota. -/
def runRates (Z : ℕ → ℝ) : List ℝ :=
  [pairRate Z 0 3,pairRate Z 0 0,pairRate Z 1 1,
   pairRate Z 2 2,pairRate Z 3 3,pairRate Z 4 4]

theorem ready_table :
    runRates (fun _ => 1) = [1,1,1,1,1,1] ∧
    runRates (hit 13) = [4/15,0,0,4/15,4/15,0] ∧
    runRates (hit 18) = [2/15,0,0,0,2/5,0] := by
  norm_num [runRates,pairRate,orientedRate,slotRate,uCode,dCode,hit]

/-- Include any bounded contribution of strays that cross run boundaries.
The base case with no strays takes X = value15 rows Z and C = 0. -/
def update (rows : Rows) (census : Census rows) (fresh : Fresh rows)
    (Z : ℕ → ℝ) (h : UnitTest Z) (X : Count) (C : ℝ)
    (extra : ∀ᶠ k in atTop, ∀ s : Sample k, |X k s - value15 rows Z k s| ≤ C / (2:ℝ)^k) :
    Update X (predicted15 Z) where
  noise := noise rows fresh Z h
  round := C
  budget := by
    filter_upwards [extra,reconcile rows census fresh Z h] with k hx he
    intro s
    rw [← he]
    exact hx s

def exactUpdate (rows : Rows) (census : Census rows) (fresh : Fresh rows)
    (Z : ℕ → ℝ) (h : UnitTest Z) :
    Update (value15 rows Z) (predicted15 Z) :=
  update rows census fresh Z h _ 0 (Eventually.of_forall (by simp))

theorem hit_unit (j : ℕ) : UnitTest (hit j) := by
  intro i
  unfold hit
  split <;> norm_num

/-- A Ready witness for the six represented classes. -/
def ready (rows : Rows) (census : Census rows) (fresh : Fresh rows) : Ready where
  total := value15 rows (fun _ => 1)
  c13 := value15 rows (hit 13)
  c18 := value15 rows (hit 18)
  allStep := exactUpdate rows census fresh _ (fun _ => ⟨zero_le_one,le_rfl⟩)
  step13 := exactUpdate rows census fresh _ (hit_unit 13)
  step18 := exactUpdate rows census fresh _ (hit_unit 18)

theorem ready_matching (rows : Rows) (census : Census rows) (fresh : Fresh rows) :
    let r := ready rows census fresh
    Forecast r.left13 (9998/39375) ∧ Forecast r.left18 (8752/39375) ∧
    Forecast r.mixed (8752/39375) ∧ Forecast r.pair13 (623/39375) ∧
    Forecast r.use13 0 ∧ Forecast (fun k σ => r.left18 k σ - r.mixed k σ) 0 ∧
    Forecast (fun k σ => r.others k σ - r.first k σ) 0 :=
  (ready rows census fresh).matching

end
end HeapBounds.Inventory.Lower.Fifteen

#print axioms HeapBounds.Inventory.Lower.Fifteen.observed_code
#print axioms HeapBounds.Inventory.Lower.Fifteen.interleaving_average
#print axioms HeapBounds.Inventory.Lower.Fifteen.ready_probabilities
#print axioms HeapBounds.Inventory.Lower.Fifteen.ready_table
#print axioms HeapBounds.Inventory.Lower.Fifteen.update
#print axioms HeapBounds.Inventory.Lower.Fifteen.ready_matching
