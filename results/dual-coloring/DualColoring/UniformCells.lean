import DualColoring.UniformBase
import DualColoring.CliqueCell
import DualColoring.TapeRAM

/-!
# Uniform clique initialization

Each tag is read at its triangular offset in the tape prefix. The index
formula eliminates key enumeration and edge searches. Membership scans,
slot reads, the two nested loops for nonadjacency, and the tag product
all contribute directly to the measured cost of each cell.
-/
namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution Circuit Sieve

/-- Reference tag specification by key search. -/
def tag (q z : Nat) (keys : List Edge) (xs : Vec) (e : Edge) : Nat :=
  if e ∈ keys then (xs[keys.idxOf e]?.map (· % q)).getD z else z

def draws (S : Supply) (N : Nat) (xs : List Nat) :=
  tagValue (names N) [] (xs.map (unpack S)) []

theorem tag_eq (S : Supply) (N : Nat) (xs : List Nat) (e : Edge) :
    tag S.values.length (enc S 0) (names N) xs.toArray e = enc S (draws S N xs e) := by
  rw [tag,draws,tag_at,List.getElem?_map,List.getElem?_toArray]
  split
  · cases xs[(names N).idxOf e]? <;> simp [enc_unpack]
  · rfl

variable {G : Graph} {v N t : Nat}


private theorem names_succ (n : Nat) :
    names (n+1) = names n ++ (List.range n).map (n, ·) := by
  simp [names, List.range_succ]

private theorem row_index (x : Nat) {u n : Nat} (h : u < n) :
    ((List.range n).map (x, ·)).idxOf (x,u) = u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.idxOf_append]
    by_cases lt : u < n
    · rw [if_pos (by simp [lt]), ih lt]
    · have e : u = n := by omega
      simp [e]

private theorem names_index {u : Nat} (hu : u < v) (hv : v < N) :
    (names N).idxOf (v,u) = (names v).length + u := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [names_succ, List.idxOf_append]
    by_cases lt : v < n
    · rw [if_pos (mem_names.mpr ⟨hu,lt⟩), ih lt]
    · have e : n = v := by omega
      subst n
      rw [if_neg (by simp [mem_names]), row_index _ hu, Nat.add_comm]

private theorem names_card (v : Nat) : (names v).length = (v*v - v) / 2 := by
  have size : 2 * (names v).length + v = v*v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [names_succ, List.length_append, List.length_map, List.length_range,
        Nat.succ_mul v (v+1), Nat.mul_succ v v]
      omega
  omega

/-- Row v stores the earlier neighbors u at positions v(v-1)/2 + u. -/
def directTag (q z N : Nat) (xs : Vec) (v u : Nat) : Work Nat :=
  tick 24 (if u < v ∧ v < N then
    (xs[(v*v - v)/2 + u]?.map (· % q)).getD z else z)

theorem directTag_eq (q z N : Nat) (xs : Vec) (v u : Nat) :
    (directTag q z N xs v u).val = tag q z (names N) xs (v,u) := by
  rw [directTag, tick_val, tag]
  by_cases h : u < v ∧ v < N
  · rw [if_pos h, if_pos (mem_names.mpr h), names_index h.1 h.2, names_card]
  · rw [if_neg h, if_neg (fun m => h (mem_names.mp m))]

/-- Each list step handles one index and advances the pointer. -/
def fetch : List Nat → Nat → Work Nat
  | [], _ => tick 4 0
  | a :: _, 0 => tick 8 a
  | _ :: l, j+1 => do
    let y ← fetch l j
    tick 8 y

theorem fetch_eq (l : List Nat) (i : Nat) :
    (fetch l i).val = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem fetch_cost (l : List Nat) (i : Nat) :
    (fetch l i).cost ≤ 4 + 8*l.length := by
  induction l generalizing i with
  | nil => simp [fetch]
  | cons a l ih =>
    cases i with
    | zero => simp only [fetch, tick_cost, List.length_cons]; omega
    | succ i =>
      simp only [fetch, tick_cost, bind_cost, List.length_cons]
      have := ih i
      omega

def tagProd (T : Ops) (z o : Nat) (J : Slots G v N t) (xs : Vec) :
    List Nat → Work Nat
  | [] => tick 2 o
  | i :: is => do
    let u ← fetch J.points i
    let a ← directTag T.q z N xs v u
    let r ← tagProd T z o J xs is
    tick 16 (alu T true a r)

theorem tagProd_eq (S : Supply) (J : Slots G v N t) (xs : List Nat) (p : List Nat) :
    (tagProd (ops S) (enc S 0) (enc S 1) J xs.toArray p).val =
      enc S (prod (fun i => draws S N xs (v,slotLeaf J i)) p) := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    simp only [tagProd, prod, bind_val, tick_val, fetch_eq, directTag_eq,
      show (ops S).q = S.values.length from rfl, tag_eq, ih, alu_enc, ↓reduceIte]
    rfl

theorem tagProd_cost (T : Ops) (z o : Nat) (J : Slots G v N t)
    (xs : Vec) (p : List Nat) :
    (tagProd T z o J xs p).cost ≤ 2 + p.length * (44 + 8*t) := by
  induction p with
  | nil => simp [tagProd]
  | cons i is ih =>
    have h := fetch_cost J.points i
    rw [J.length] at h
    simp only [tagProd, directTag, bind_cost, tick_cost, List.length_cons, Nat.succ_mul is.length]
    omega

private def activeBit (i : Nat) : List Nat → Work Bool
  | [] => tick 4 false
  | a :: l => do
    let b ← activeBit i l
    tick 8 (i == a || b)

private theorem active_eq (i : Nat) (l : List Nat) :
    (activeBit i l).val = l.contains i := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [activeBit, bind_val, tick_val, List.contains_cons, ih]

private theorem active_cost (i : Nat) (l : List Nat) :
    (activeBit i l).cost = 4 + 8*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [activeBit, bind_cost, tick_cost, ih, List.length_cons]
    omega

private def every (f : Nat → Work Bool) : List Nat → Work Bool
  | [] => tick 4 true
  | i :: l => do
    let a ← f i
    let b ← every f l
    tick 8 (a && b)

private theorem every_eq (f : Nat → Work Bool) (l : List Nat) :
    (every f l).val = l.all (fun i => (f i).val) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [every, bind_val, tick_val, ih, List.all_cons]

private theorem every_cost (f : Nat → Work Bool) (l : List Nat)
    {c : Nat} (h : ∀ i, (f i).cost ≤ c) :
    (every f l).cost ≤ 4 + l.length*(c+8) := by
  induction l with
  | nil => simp [every]
  | cons i l ih =>
    simp only [every, bind_cost, tick_cost, List.length_cons, Nat.succ_mul l.length]
    have := h i
    omega

/-- Relabeled adjacency can use two scans of the N surviving vertices
and one random access to the input matrix. -/
def testCell (J : Slots G v N t) (p : List Nat) : Work Bool := do
  let active ← every (fun i => activeBit i J.active) p
  let leaves ← walk p (fetch J.points)
  let block := v :: leaves
  let independent ← every (fun x =>
    every (fun y => tick (32*(N+1)) (!G.adj x y)) block) block
  tick 8 (active && independent)

theorem testCell_eq (J : Slots G v N t) (p : List Nat) :
    (testCell J p).val = validCell J p := by
  simp only [testCell, bind_val, tick_val, every_eq, active_eq, walk_val, fetch_eq]
  rfl

theorem testCell_cost (J : Slots G v N t) (p : List Nat) :
    (testCell J p).cost ≤ 128*(p.length+1)^2*(N+t+1) := by
  have size : J.active.length ≤ N := Nat.le_trans J.size
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))
  have a := every_cost (fun i => activeBit i J.active) p
    (c := 4+8*N) (fun i => by rw [active_cost]; omega)
  have b := walk_bound p (fetch J.points) (c := 4+8*t) (fun i _ => by
    simpa only [J.length] using fetch_cost J.points i)
  let block := v :: (walk p (fetch J.points)).val
  have d := every_cost (fun x =>
    every (fun y => tick (32*(N+1)) (!G.adj x y)) block) block
    (fun x => every_cost _ _ (c := 32*(N+1)) (fun y => Nat.le_refl _))
  refine Nat.le_trans (Nat.add_le_add a (Nat.add_le_add b
    (Nat.add_le_add d (Nat.le_refl 8)))) ?_
  simp only [block, List.length_cons, walk_val, List.length_map]
  grind

def initCell (T : Ops) (z o : Nat) (J : Slots G v N t)
    (xs : Vec) (s : Mask) : Work Nat := do
  let p ← walk s (fun i => tick 8 (t-1-i))
  let good ← testCell J p
  let a ← tagProd T z o J xs p
  tick 4 (if good then a else z)

def init (T : Ops) (z o : Nat) (J : Slots G v N t) (xs : Vec) : Work Vec :=
  tab t (initCell T z o J xs)

theorem init_rep (S : Supply) (J : Slots G v N t) (xs : List Nat) :
    Rep S t (init (ops S) (enc S 0) (enc S 1) J xs.toArray).val
      (1 + total (G.choices.atRoot v)
        (weight (gen (tower S.param.ct t).model ∘ J.slot)
          ((tower S.param.ct t).model.y (draws S N xs)) v)) := by
  intro s hs
  simp only [init, read_tab _ _ hs, initCell, bind_val, tick_val, walk_val, testCell_eq,
    tagProd_eq, coeff_clique_cell _ _ _ _ hs, cliqueCell, positions]
  split <;> rename_i h <;> first | erw [ite_eq_left h] | erw [ite_eq_right h]

private theorem initCell_cost (T : Ops) (z o : Nat) (J : Slots G v N t)
    (xs : Vec) (ht : t ≤ N) (s : Mask) (hs : s ∈ masks (layout t)) :
    (initCell T z o J xs s).cost ≤ 512 * (N+1)^3 := by
  let f := fun i => tick 8 (t-1-i)
  let p := (walk s f).val
  have h := Nat.le_trans (mask_le hs) ht
  have hp : p.length ≤ N := by simpa only [p, walk_val, List.length_map] using h
  have a := walk_bound s f (c := 8) (fun _ _ => Nat.le_refl _)
  have b := testCell_cost J p
  have c := tagProd_cost T z o J xs p
  refine Nat.le_trans (Nat.add_le_add a
    (Nat.add_le_add b (Nat.add_le_add c (Nat.le_refl 4)))) ?_
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left 128
    (Nat.pow_le_pow_left (Nat.succ_le_succ hp) 2)) (show N+t+1 ≤ 2*(N+1) by omega)
  have w := Nat.mul_le_mul hp (show 44+8*t ≤ 44+8*N by omega)
  grind

theorem init_cost (T : Ops) (z o : Nat) (J : Slots G v N t) (xs : Vec) (ht : t ≤ N) :
    (init T z o J xs).cost ≤ 640 * (N+1)^3 * 2^t := by
  have h := tab_bound _ _ (initCell_cost T z o J xs ht)
  have k : (t+1)^2 ≤ (N+1)^3 := Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ ht) 2)
    (Nat.pow_le_pow_right (Nat.succ_pos N) (by decide))
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

end DualColoring.Uniform
