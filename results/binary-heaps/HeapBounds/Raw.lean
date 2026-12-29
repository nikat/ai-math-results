import HeapBounds.Truncation

/-! Height truncation before any limit is specified.

This module computes real masses and integer grid counts side by side.
Pruning sets only the grid coordinate to zero. The exact law retains all
histories, so this specification is intended for reasoning, not as a fast
implementation. The finite grid deficits and the cost information are
input data. No limiting values are fields of `Raw`.
-/

namespace HeapBounds.Truncation
open Filter Topology Finset Pricing
noncomputable section

/-- Eight ideal finite-height contributions in per-key units. -/
structure Sequences where
  ordinary : ℕ → ℝ
  firstFive : ℕ → ℝ
  g6 : ℕ → ℝ
  g7 : ℕ → ℝ
  g8 : ℕ → ℝ
  j6 : ℕ → ℝ
  j7 : ℕ → ℝ
  j8 : ℕ → ℝ

def Evidence.seq {b a : ℝ} {p : Prices} (e : Evidence b a p) : Sequences :=
  ⟨e.ordinary.seq, e.firstFive.seq, e.g6.seq, e.g7.seq, e.g8.seq,
   e.j6.seq, e.j7.seq, e.j8.seq⟩

namespace Routing

/-- A table entry carries a proof that the integer count underestimates
the real mass in grid units. The constructors below derive this inequality. -/
structure Cell where
  mass : ℝ
  units : ℕ
  lower : (units : ℝ) / 2^112 ≤ mass

def initial : Cell := ⟨1, 2^112, by norm_num⟩

def combine (a b : Cell) : Cell :=
  ⟨a.mass + b.mass, a.units + b.units, by
    rw [Nat.cast_add, add_div]
    exact add_le_add a.lower b.lower⟩

theorem floor_bound (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (show (0 : ℝ) < b by exact_mod_cast hb)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

/-- A split processes one integer contribution before combining equal keys. -/
def splitCell (x : Cell) (a b : ℕ) (hb : 0 < b) : Cell :=
  ⟨x.mass * a / b, x.units * a / b, by
    have h := floor_bound (x.units * a) b hb
    rw [Nat.cast_mul] at h
    calc
      _ ≤ ((x.units : ℝ) * a / b) / 2^112 :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = (x.units : ℝ) / 2^112 * a / b := by ring
      _ ≤ x.mass * a / b := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right x.lower (by positivity)) (by positivity)⟩

def prune (p : Prop) [Decidable p] (x : Cell) : Cell :=
  ⟨x.mass, if p then x.units else 0, by
    split
    · exact x.lower
    · simp only [Nat.cast_zero, zero_div]
      exact (show 0 ≤ (x.units : ℝ) / 2^112 by positivity).trans x.lower⟩

abbrev Table (α : Type) := List (α × Cell)

def total {α : Type} (t : Table α) : ℝ :=
  (t.map fun r => r.2.mass).sum

def insertCell {α : Type} [DecidableEq α] (e : α × Cell) : Table α → Table α
  | [] => [e]
  | y :: ys =>
    if e.1 = y.1 then (y.1, combine e.2 y.2) :: ys
    else y :: insertCell e ys

def collect {α : Type} [DecidableEq α] (t : Table α) : Table α :=
  t.foldr insertCell []

theorem total_cons {α : Type} (r : α × Cell) (rs : Table α) :
    total (r :: rs) = r.2.mass + total rs := by simp [total]

theorem total_insert {α : Type} [DecidableEq α] (e : α × Cell) (t : Table α) :
    total (insertCell e t) = e.2.mass + total t := by
  induction t with
  | nil => simp [insertCell, total]
  | cons y ys ih =>
    rw [insertCell]
    split
    · rw [total_cons, total_cons]
      change (e.2.mass + y.2.mass) + _ = _
      exact add_assoc _ _ _
    · rw [total_cons, ih, total_cons]
      exact add_left_comm _ _ _

theorem total_collect {α : Type} [DecidableEq α] (t : Table α) :
    total (collect t) = total t := by
  induction t with
  | nil => rfl
  | cons y ys ih =>
    change total (insertCell y (collect ys)) = _
    rw [total_insert, ih, total_cons]

theorem total_flat {α β : Type} (t : Table α) (f : α × Cell → Table β)
    (pres : ∀ r, total (f r) = r.2.mass) :
    total (t.flatMap f) = total t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, total_cons]
    have app (a b : Table β) : total (a ++ b) = total a + total b := by
      simp [total]
    rw [app, pres, ih]

theorem total_map {α β : Type} (t : Table α) (f : α × Cell → β × Cell)
    (pres : ∀ r, (f r).2.mass = r.2.mass) :
    total (t.map f) = total t := by
  induction t with
  | nil => rfl
  | cons e t ih => rw [List.map_cons, total_cons, pres, ih, total_cons]

/-- True denotes H and false denotes L. The direction bit is true if
the current winner lies on the path to the observed child. -/
abbrev Word := List Bool
abbrev State := Bool × Word

def emit (z : State) (letter : Bool) : Word :=
  if z.1 then z.2 ++ [letter] else z.2

/-- There are m keys per child. Low redraws both have mass m/(2m+1). -/
def moves (m : ℕ) (letter : Bool) (e : State × Cell) : Table State :=
  let z := e.1
  let x := e.2
  if letter then [((z.1, emit z true), x)]
  else
    let a := splitCell x 1 (2*m+1) (Nat.succ_pos _)
    let b := splitCell x m (2*m+1) (Nat.succ_pos _)
    [((z.1, emit z true), a), ((true, emit z false), b), ((false, emit z false), b)]

theorem total_moves (m : ℕ) (letter : Bool) (e : State × Cell) :
    total (moves m letter e) = e.2.mass := by
  cases letter
  · simp [moves, total, splitCell]
    field_simp
    ring
  · simp [moves, total]

def readWord (m : ℕ) : Word → Table State → Table State
  | [], t => t
  | letter :: rest, t => readWord m rest (collect (t.flatMap (moves m letter)))

theorem total_read (m : ℕ) (w : Word) (t : Table State) :
    total (readWord m w t) = total t := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => rw [readWord, ih, total_collect, total_flat _ _ (total_moves m a)]

def closeWord (len : ℕ) (e : State × Cell) : Word × Cell :=
  (e.1.2, prune (e.1.2.length ≤ len ∧ 2^112 / 10^16 ≤ e.2.units) e.2)

/-- Keep each incoming word separate up to the length and mass cuts. -/
def oneWord (m len : ℕ) (e : Word × Cell) : Table Word :=
  let x := splitCell e.2 1 2 (by decide)
  let t : Table State := [((true, []), x), ((false, []), x)]
  (readWord m (false :: e.1) t).map (closeWord len)

theorem total_one (m len : ℕ) (e : Word × Cell) :
    total (oneWord m len e) = e.2.mass := by
  unfold oneWord
  dsimp only
  rw [total_map _ (closeWord len) (fun _ => rfl), total_read]
  simp [total, splitCell]

/-- Descend from height k+r to k. Merge equal output words after
forgetting the direction from the preceding level. -/
def descend (k : ℕ) : ℕ → Table Word → Table Word
  | 0, t => t
  | r+1, t =>
    let m := 2^(k+r+1)-1
    let len := if r = 0 then 8 else 9
    descend k r (collect (t.flatMap (oneWord m len)))

theorem total_descend (k r : ℕ) (t : Table Word) :
    total (descend k r t) = total t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [descend]
    dsimp only
    rw [ih, total_collect, total_flat _ _ (total_one _ _)]

def finalCut (digits : ℕ) (e : Word × Cell) : Word × Cell :=
  (e.1, prune (2^112 / 10^digits < e.2.units) e.2)

def run (k digits : ℕ) : Table Word :=
  (descend k (50-k) [([], initial)]).map (finalCut digits)

theorem total_run (k digits : ℕ) : total (run k digits) = 1 := by
  unfold run
  rw [total_map _ (finalCut digits) (fun _ => rfl), total_descend]
  simp [total, initial]

theorem sum_indexed {α : Type} {M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  change (List.map (f ∘ l.get) (List.finRange l.length)).sum = _
  rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]

/-- A finite tally for the prescribed recurrence. The equality gives
provenance, so neither a lower-mass hypothesis nor a normalization
hypothesis is needed. -/
structure Tally (k digits : ℕ) (d : ℝ) where
  rows : Table Word
  source : rows = run k digits
  deficit : (((rows.map (fun r => r.2.units)).sum : ℕ) : ℝ) + d = 2^112

def Tally.grid {k digits : ℕ} {d : ℝ} (g : Tally k digits d) : Grid d where
  size := g.rows.length
  full := fun i => (g.rows.get i).2.mass
  kept := fun i => ((g.rows.get i).2.units : ℝ) / 2^112
  nonneg := fun i => by positivity
  lower := fun i => (g.rows.get i).2.lower
  norm := by
    rw [sum_indexed g.rows (fun r => r.2.mass)]
    change total g.rows = 1
    rw [g.source, total_run]
  deficit := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_indexed g.rows (fun r => r.2.units)]
    have h := g.deficit
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    field_simp
    linarith

end Routing

open Routing

/-! Raw inputs carry the finite checks and one-step laws. -/

structure RawBase where
  seq : ℕ → ℝ
  step : OrdinarySteps seq 50
  table : Tally 5 14 massR
  price : Fin table.grid.size → ℝ
  bound : ∀ i, price i ∈ Set.Icc 0 (252 + 45 * 22)
  fixed : ℝ
  cut : seq 50 = fixed + table.grid.value price / 64

def RawBase.center (e : RawBase) : ℝ :=
  e.fixed + e.table.grid.retain e.price / 64

def RawBase.attach (e : RawBase) {b : ℝ} (h : Tendsto e.seq atTop (𝓝 b)) :
    Base b := ⟨e.seq, h, e.step, e.table.grid, e.price, e.bound, e.fixed, e.cut⟩

structure RawChange (k s : ℕ) (scale d cap : ℝ) where
  seq : ℕ → ℝ
  step : GeometricSteps seq 50 (hitCharge k s scale)
  table : Tally k 13 d
  price : Fin table.grid.size → ℝ
  bound : ∀ i, |price i| ≤ wordBound k s
  cut : seq 50 = scale * table.grid.value price
  omitted : Omitted cap

def RawChange.center {k s : ℕ} {scale d cap : ℝ} (e : RawChange k s scale d cap) : ℝ :=
  scale * e.table.grid.retain e.price - e.omitted.value

def RawChange.attach {k s : ℕ} {scale d cap : ℝ} (e : RawChange k s scale d cap)
    {r : ℝ} (h : Tendsto e.seq atTop (𝓝 r)) : Change r k s scale d cap :=
  ⟨e.seq, h, e.step, e.table.grid, e.price, e.bound, e.cut, e.omitted⟩

/-- The raw sequence is in per-key units. The positive divisor recovers
the corresponding conditional price for the accounting record. -/
theorem RawChange.conditional {k s : ℕ} {scale d cap : ℝ} (e : RawChange k s scale d cap)
    (hs : 0 ≤ scale) {factor : ℝ} (hf : 0 < factor) :
    ∃ p : ℝ, Tendsto e.seq atTop (𝓝 (factor * p)) := by
  obtain ⟨r, hr, _⟩ := geometric_converges (by unfold hitCharge; positivity) e.step
  exact ⟨r / factor, by rw [mul_div_cancel₀ _ hf.ne']; exact hr⟩

structure Raw where
  ordinary : RawBase
  firstFive : RawChange 5 1 scale5 mass5 0
  g6 : RawChange 6 0 (y/128) mass6 5891436697810
  g7 : RawChange 7 0 (q7/256) mass7 598146373070
  g8 : RawChange 8 0 (q8/512) mass8 1712647772979
  j6 : RawChange 6 1 (scale6*accept6) mass6 1410958453623
  j7 : RawChange 7 1 scale7 mass7 415861237657
  j8 : RawChange 8 1 scale8 mass8 406419264455
  floorR : CenterCheck 15190252181447340969 ordinary.center
  floor5 : CenterCheck (-77245532640542) firstFive.center
  floorG : CenterCheck (-278747881121914) (g6.center + g7.center + g8.center)
  floorJ : CenterCheck (-133128891154529) (j6.center + j7.center + j8.center)

def Raw.seq (d : Raw) : Sequences :=
  ⟨d.ordinary.seq, d.firstFive.seq, d.g6.seq, d.g7.seq, d.g8.seq,
    d.j6.seq, d.j7.seq, d.j8.seq⟩

/-- All eight limits are constructed using the one-step laws alone.
The equalities of sequences are definitional for the evidence produced. -/
theorem Raw.complete (d : Raw) :
    ∃ (b a : ℝ) (p : Pricing.Prices) (e : Evidence b a p), e.seq = d.seq := by
  have hy : 0 < y/128 := div_pos supply.1 (by norm_num)
  have hv := supply.2.2.1
  have h7 : 0 < q7/256 := div_pos supply.2.2.2.1 (by norm_num)
  have h8 : 0 < q8/512 := div_pos supply.2.2.2.2.1 (by norm_num)
  have hw : 0 < w6 := by unfold w6; positivity
  have hw' : 0 < w7 := by unfold w7; positivity
  have hj6 : 0 < scale6 := by unfold scale6; positivity
  have hj7 : 0 < scale7 := by unfold scale7; positivity
  have hj8 : 0 < scale8 := by unfold scale8; positivity
  have hac : 0 < accept6 := by rw [accept6_exact]; positivity
  obtain ⟨b, hb, _⟩ := ordinary_converges d.ordinary.step
  obtain ⟨a, ha, _⟩ :=
    geometric_converges (by unfold hitCharge scale5; positivity) d.firstFive.step
  obtain ⟨g6, hg6⟩ := d.g6.conditional hy.le hy
  obtain ⟨g7, hg7⟩ := d.g7.conditional h7.le h7
  obtain ⟨g8, hg8⟩ := d.g8.conditional h8.le h8
  obtain ⟨j6, hj6'⟩ := d.j6.conditional (mul_pos hj6 hac).le hj6
  obtain ⟨j7, hj7'⟩ := d.j7.conditional hj7.le hj7
  obtain ⟨j8, hj8'⟩ := d.j8.conditional hj8.le hj8
  let p : Prices := ⟨g6,g7,g8,j6,j7,j8⟩
  let e : Evidence b a p :=
    ⟨d.ordinary.attach hb, d.firstFive.attach ha, d.g6.attach hg6,
     d.g7.attach hg7, d.g8.attach hg8, d.j6.attach hj6',
     d.j7.attach hj7', d.j8.attach hj8', d.floorR, d.floor5, d.floorG, d.floorJ⟩
  exact ⟨b,a,p,e,rfl⟩

/-- Sum of the eight ideal finite-height terms in the order used by the
comparison ledger. -/
def Sequences.sum (s : Sequences) (n : ℕ) : ℝ :=
  s.ordinary n + s.firstFive n + (s.g6 n + s.g7 n + s.g8 n) +
    (s.j6 n + s.j7 n + s.j8 n)

theorem Evidence.sum_limit {b a : ℝ} {p : Prices} (e : Evidence b a p) :
    Tendsto e.seq.sum atTop (𝓝 (b + a + guards p + firsts p)) :=
  ((e.ordinary.limit.add e.firstFive.limit).add
    ((e.g6.limit.add e.g7.limit).add e.g8.limit)).add
    ((e.j6.limit.add e.j7.limit).add e.j8.limit)

/-- There is no limiting parameter in the hypotheses of this corollary. -/
theorem Raw.enclosure (d : Raw) :
    ∃ r ∈ Set.Icc (1.518976305912613 : ℝ) 1.518976305944523,
      Tendsto d.seq.sum atTop (𝓝 r) := by
  obtain ⟨b,a,p,e,eq⟩ := d.complete
  rw [← eq]
  exact ⟨_, e.enclose, e.sum_limit⟩

end
end HeapBounds.Truncation

#print axioms HeapBounds.Truncation.Routing.total_run
#print axioms HeapBounds.Truncation.Routing.Tally.grid
#print axioms HeapBounds.Truncation.Raw.complete
#print axioms HeapBounds.Truncation.Raw.enclosure
