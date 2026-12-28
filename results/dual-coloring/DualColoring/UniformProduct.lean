import DualColoring.UniformBase

/-!
# Uniform ranked product on word arrays

A column is a dense array of encoded coefficients. Lift the two input
arrays by rank, apply a butterfly sweep to each column and store all
columns in two arrays of handles. For each output rank build one column
of dot products and run an inverse sweep. A final scan extracts the
diagonal. The computation only uses the operation tables and numeric
input data. No instructions or data-dependent functions are generated.

Per mask read or manipulation allow 16(t+1)² word operations, per field
lookup ten, and charge loop bookkeeping separately. Array collections
store handles so materializing an outer array does not copy its columns.
-/

namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution Circuit

namespace Ranked

abbrev Grid := Array Vec

def getCol (a : Grid) (r : Nat) := a[r]?.getD #[]

/-- Range generation and materializing the array of column handles. -/
def collect (t : Nat) (f : Nat → Work Vec) : Work Grid :=
  let out := walk (List.range (t+1)) f
  ⟨out.val.toArray, out.cost + 16 * (t+1)⟩

/-- The mask membership test, erase, two reads, one lookup and loop overhead. -/
def pass (T : Ops) (t j : Nat) (a : Vec) : Work Vec :=
  tab t fun s => tick (64*(t+1)^2 + 16)
    (if j ∈ s then alu T false (read a (s.erase j)) (read a s) else read a s)

def passes (T : Ops) (t : Nat) (a : Vec) : Mask → Work Vec
  | [] => tick 2 a
  | j :: d =>
    let prev := passes T t a d
    let out := pass T t j prev.val
    ⟨out.val, prev.cost + out.cost + 4⟩

/-- Materialize one column and transform it. Include generating the layout. -/
def transform (T : Ops) (t : Nat) (f : Mask → Work Nat) : Work Vec :=
  let a := tab t f
  let b := passes T t a.val (layout t)
  ⟨b.val, a.cost + b.cost + 16*(t+1)⟩

def liftCol (T : Ops) (z t : Nat) (a : Vec) (r : Nat) : Work Vec :=
  transform T t fun s =>
    tick (32*(t+1)^2 + 4) (if s.length = r then read a s else z)

/-- Per term, two handle loads, two mask reads, multiplication and addition.
The remaining charge includes range generation, indexing and loop control. -/
def dot (T : Ops) (z t r : Nat) (a b : Grid) (s : Mask) :
    List Nat → Work Nat
  | [] => tick 4 z
  | i :: l =>
    let tail := dot T z t r a b s l
    let x := read (getCol a i) s
    let y := read (getCol b (r-i)) s
    ⟨alu T false (alu T true x y) tail.val, tail.cost + (32*(t+1)^2 + 48)⟩

def pairCol (T : Ops) (z t : Nat) (a b : Grid) (r : Nat) : Work Vec :=
  transform T t fun s => dot T z t r a b s (List.range (r+1))

def diagonal (t : Nat) (a : Grid) : Work Vec :=
  tab t fun s => tick (32*(t+1)^2 + 8) (read (getCol a s.length) s)

end Ranked

open Ranked

def product (T : Ops) (z t : Nat) (X Y : Vec) : Work Vec :=
  let a := collect t (liftCol T z t X)
  let b := collect t (liftCol T z t Y)
  let c := collect t (pairCol T z t a.val b.val)
  let d := diagonal t c.val
  ⟨d.val, a.cost + b.cost + c.cost + d.cost + 16⟩

namespace Ranked

variable {S : Supply} {t : Nat} {X : Vec} {f : Mask → S.carrier}

private def Column (S : Supply) (t : Nat) (X : Vec) (f : Mask → S.carrier) : Prop :=
  ∀ s ∈ masks (layout t), read X s = enc S (f s)

private def ByRank (S : Supply) (t : Nat) (a : Grid) (g : Nat → Mask → S.carrier) : Prop :=
  ∀ r ≤ t, Column S t (getCol a r) (g r)

private theorem pass_rep (j : Nat) (h : Column S t X f) :
    Column S t (pass (ops S) t j X).val (butterfly j f) := by
  intro s hs
  rw [pass, read_tab _ _ hs, butterfly]
  by_cases hj : j ∈ s
  · have he : s.erase j ∈ masks (layout t) :=
      mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs))
    simp only [tick, hj, ↓reduceIte, h _ he, h _ hs, alu_enc]
    rfl
  · simp only [tick, hj, ↓reduceIte, h _ hs]

private theorem passes_rep (d : Mask) (h : Column S t X f) :
    Column S t (passes (ops S) t X d).val (sweep d f) := by
  induction d with
  | nil => exact h
  | cons j d ih => exact pass_rep j ih

private theorem transform_rep {p : Mask → Work Nat}
    (h : ∀ s ∈ masks (layout t), (p s).val = enc S (f s)) :
    Column S t (transform (ops S) t p).val (sweep (layout t) f) := by
  refine passes_rep (layout t) (X := (tab t p).val) ?_
  exact fun _ hs => (read_tab t p hs).trans (h _ hs)

private theorem collect_rep {g : Nat → Mask → S.carrier} {p : Nat → Work Vec}
    (h : ∀ r ≤ t, Column S t (p r).val (g r)) :
    ByRank S t (collect t p).val g := by
  intro r hr
  rw [getCol, collect]
  simp only [List.getElem?_toArray, walk_val, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hr), Option.map_some, Option.getD_some]
  exact h r hr

private theorem lift_rep (h : Column S t X f) :
    ByRank S t (collect t (liftCol (ops S) (enc S 0) t X)).val (columns (layout t) f) := by
  refine collect_rep fun r _ => ?_
  unfold columns liftCol
  refine transform_rep fun s hs => ?_
  by_cases hr : s.length = r <;> simp only [tick, hr, ↓reduceIte, h _ hs]

variable {a b : Grid} {g k : Nat → Mask → S.carrier}

private theorem dot_rep (ha : ByRank S t a g) (hb : ByRank S t b k)
    {r : Nat} (hr : r ≤ t) {s : Mask} (hs : s ∈ masks (layout t))
    (l : List Nat) (small : ∀ i ∈ l, i ≤ r) :
    (dot (ops S) (enc S 0) t r a b s l).val =
      enc S (total l (fun i => g i s * k (r-i) s)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := small i List.mem_cons_self
    simp only [dot, total, ha i (by omega) s hs, hb (r-i) (by omega) s hs,
      ih (fun j hj => small j (List.mem_cons_of_mem _ hj)), alu_enc]
    rfl

private theorem combine_rep (ha : ByRank S t a g) (hb : ByRank S t b k) :
    ByRank S t (collect t (pairCol (ops S) (enc S 0) t a b)).val
      (fun r => sweep (layout t) (rowProduct g k r)) := by
  refine collect_rep fun r hr => ?_
  unfold pairCol
  exact transform_rep fun _ hs =>
    dot_rep ha hb hr hs _ (fun _ hi => Nat.le_of_lt_succ (List.mem_range.mp hi))

end Ranked

theorem product_rep {S : Supply} {t : Nat} {X Y : Vec}
    {x y : (tower S.param.ct t).carrier} (hx : Rep S t X x) (hy : Rep S t Y y) :
    Rep S t (product (ops S) (enc S 0) t X Y).val (x*y) := by
  have left : Column S t X (coeff S.param.ct t x) := hx
  have right : Column S t Y (coeff S.param.ct t y) := hy
  have out := combine_rep (lift_rep left) (lift_rep right)
  intro s hs
  have len := (mem_masks.mp hs).length_le
  simp only [layout, List.length_reverse, List.length_range] at len
  simp only [product, diagonal, read_tab _ _ hs, tick, coeff_mul_fast S.param.ct t x y hs]
  exact out s.length len _ hs

namespace Ranked

private def oneBound (t : Nat) := (64*(t+1)^2 + 16 + 64*(t+1)^2)*2^t

private theorem pass_cost (T : Ops) (t j : Nat) (a : Vec) :
    (pass T t j a).cost ≤ oneBound t :=
  tab_bound _ _ (fun _ _ => Nat.le_refl _)

private theorem passes_cost (T : Ops) (t : Nat) (a : Vec) (d : Mask) :
    (passes T t a d).cost ≤ 2 + d.length * (oneBound t + 4) := by
  induction d with
  | nil => simp [passes]
  | cons j d ih =>
    simp only [passes, List.length_cons, Nat.succ_mul]
    have h := pass_cost T t j (passes T t a d).val
    omega

private theorem transform_cost (T : Ops) (t : Nat) (p : Mask → Work Nat)
    (h : ∀ s ∈ masks (layout t), (p s).cost ≤ 84*(t+1)^3) :
    (transform T t p).cost ≤ 300*(t+1)^3*2^t := by
  have first := tab_bound t p h
  have later := passes_cost T t (tab t p).val (layout t)
  rw [show (layout t).length = t by simp [layout]] at later
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add first later)
    (Nat.le_refl (16*(t+1)))) ?_
  unfold oneBound
  have pos := Nat.one_le_pow t 2 (by decide)
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le pos
  rw [eq]
  grind

private theorem dot_cost (T : Ops) (z t r : Nat) (a b : Grid) (s : Mask) (l : List Nat) :
    (dot T z t r a b s l).cost = 4 + l.length * (32*(t+1)^2 + 48) := by
  induction l with
  | nil => simp [dot]
  | cons i l ih =>
    simp only [dot, List.length_cons, Nat.succ_mul, ih]
    omega

private theorem lift_cost (T : Ops) (z t : Nat) (X : Vec) (r : Nat) :
    (liftCol T z t X r).cost ≤ 300*(t+1)^3*2^t := by
  apply transform_cost
  intro s _
  rw [tick_cost]
  have le : (t+1)^2 ≤ (t+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have pos := Nat.one_le_pow 2 (t+1) (Nat.succ_pos _)
  omega

private theorem pair_cost (T : Ops) (z t : Nat) (a b : Grid) (r : Nat) (hr : r ≤ t) :
    (pairCol T z t a b r).cost ≤ 300*(t+1)^3*2^t := by
  apply transform_cost
  intro s _
  rw [dot_cost, List.length_range]
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl 4)
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hr))) ?_
  grind

private theorem collect_cost (t : Nat) (p : Nat → Work Vec)
    (h : ∀ r ≤ t, (p r).cost ≤ 300*(t+1)^3*2^t) :
    (collect t p).cost ≤ 320*(t+1)^4*2^t := by
  have loop := walk_bound (List.range (t+1)) p
    (fun i hi => h i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  rw [List.length_range] at loop
  refine Nat.le_trans (Nat.add_le_add loop (Nat.le_refl (16*(t+1)))) ?_
  have pos := Nat.one_le_pow t 2 (by decide)
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le pos
  rw [eq]
  grind

private theorem diagonal_cost (t : Nat) (a : Grid) :
    (diagonal t a).cost ≤ (32*(t+1)^2 + 8 + 64*(t+1)^2)*2^t :=
  tab_bound _ _ (fun _ _ => Nat.le_refl _)

end Ranked

theorem product_cost_sharp (T : Ops) (z t : Nat) (X Y : Vec) :
    (product T z t X Y).cost ≤ 1080*(t+1)^4*2^t := by
  let a := collect t (liftCol T z t X)
  let b := collect t (liftCol T z t Y)
  let c := collect t (pairCol T z t a.val b.val)
  have ha := collect_cost t (liftCol T z t X) (fun r _ => lift_cost T z t X r)
  have hb := collect_cost t (liftCol T z t Y) (fun r _ => lift_cost T z t Y r)
  have hc := collect_cost t (pairCol T z t a.val b.val) (pair_cost T z t a.val b.val)
  have hd := diagonal_cost t c.val
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) (Nat.le_refl 16)) ?_
  have pos := Nat.one_le_pow t 2 (by decide)
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le pos
  rw [eq]
  grind

theorem product_cost (T : Ops) (z t : Nat) (X Y : Vec) :
    (product T z t X Y).cost ≤ 10000*(t+1)^6*2^t := by
  exact Nat.le_trans (product_cost_sharp T z t X Y)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right (Nat.succ_pos t) (by decide))))

end DualColoring.Uniform
