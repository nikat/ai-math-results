import HeapBounds.Seven
import HeapBounds.Limit

/-!
# A seven-label comparison tree and its exact mean
The decision tree manipulates labels. The simulation lemmas compare labels
only via Prog.cmp and map them to ranks at the end of a run.
-/

namespace HeapBounds.Seven
open HeapBounds.Tree Finset

/-- The seven ranks in input order. -/
def row (σ : Ranks 7) : List ℕ := (List.range 7).map (value σ)

theorem row_injective : Function.Injective row := by
  intro σ τ eq
  have f := List.map_inj_left.mp eq
  apply Equiv.ext
  intro i
  apply Fin.ext
  have h := f i.val (List.mem_range.mpr i.isLt)
  simpa [value, i.isLt] using h

theorem row_mem (σ : Ranks 7) : row σ ∈ inputs := by
  apply (inputs_exact _).mpr
  have nd : (row σ).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    have a := List.mem_range.mp hi
    have b := List.mem_range.mp hj
    simp only [value, dite_eq_left a, dite_eq_left b] at e
    exact congrArg Fin.val (σ.injective (Fin.ext e))
  rw [List.perm_ext_iff_of_nodup nd List.nodup_range]
  intro i
  rw [row,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have b := List.mem_range.mp hj
    rw [value, dite_eq_left b]
    exact (σ ⟨j,b⟩).isLt
  · intro h
    let j := σ.symm ⟨i,h⟩
    refine ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
    rw [value, dite_eq_left j.isLt]
    exact congrArg Fin.val (σ.apply_symm_apply ⟨i,h⟩)

theorem card_seven : Fintype.card (Ranks 7) = 5040 := by
  unfold Ranks
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

theorem rows_eq : (univ : Finset (Ranks 7)).image row = inputs.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hw
    exact List.mem_toFinset.mpr (row_mem σ)
  · rw [card_image_of_injective _ row_injective, card_univ,
        List.toFinset_card_of_nodup inputs_once, card_seven, exactLaw.1]

theorem sum_rows (f : List ℕ → ℕ) :
    ∑ σ : Ranks 7, f (row σ) = (inputs.map f).sum := by
  rw [← List.sum_toFinset f inputs_once, ← rows_eq, sum_image row_injective.injOn]

def leaf (i : ℕ) := node i nil nil

def asTriple (a : Triple) : Tree := node a.root (leaf a.first) (leaf a.other)
def asTree (b : Block) : Tree := node b.root (asTriple b.first) (asTriple b.other)

/-- Read the values of the labels, without changing the shape. -/
def readTree (v : ℕ → ℕ) : Tree → Tree
  | nil => nil
  | node x l r => node (v x) (readTree v l) (readTree v r)

def readTriple (v : ℕ → ℕ) (a : Triple) : Triple :=
  ⟨v a.root, v a.first, v a.other, a.known⟩

theorem read_keys (v : ℕ → ℕ) (t : Tree) :
    (readTree v t).keys = t.keys.map v := by
  induction t <;> simp_all [keys, readTree]

theorem read_shape (v : ℕ → ℕ) (t : Tree) :
    (readTree v t).shape = t.shape := by
  induction t <;> simp_all [shape, readTree]

theorem heap_of_read (v : ℕ → ℕ) (t : Tree) :
    (readTree v t).Heap id → t.Heap v := by
  induction t with
  | nil => exact fun _ => trivial
  | node x l r ih jr =>
    rw [readTree,Heap,Heap]
    rintro ⟨a,b,h⟩
    refine ⟨ih a,jr b,?_⟩
    intro i hi
    rw [read_keys, read_keys, ← List.map_append] at h
    exact h (v i) (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem valid_tree {b : Block} (h : b.valid) : (asTree b).Heap id := by
  simp only [Block.valid, Triple.valid] at h
  simp [asTree, asTriple, leaf, Heap, keys]
  grind

/-- Prog.cmp uses a non-strict comparison. Reverse it for the strict
test used by the value-level reference computation, including ties. -/
def greater (x y : ℕ) (yes no : Prog) : Prog := .cmp y x no yes

theorem greater_run (x y : ℕ) (a b : Prog) (v : ℕ → ℕ) :
    (greater x y a b).run v = if v x > v y then a.run v else b.run v := by
  simp only [greater, Prog.run, ge_iff_le, ← not_lt, ite_not]

theorem greater_cost (x y : ℕ) (a b : Prog) (v : ℕ → ℕ) :
    (greater x y a b).cost v = 1 + if v x > v y then a.cost v else b.cost v := by
  simp only [greater, Prog.cost, ge_iff_le, ← not_lt, ite_not]

def insert3 (x hi lo : ℕ) (f : Triple → Prog) : Prog :=
  greater x hi (f ⟨x,hi,lo,true⟩) (f ⟨hi,x,lo,false⟩)

def make3 (x a b : ℕ) (f : Triple → Prog) : Prog :=
  greater a b (insert3 x a b f) (insert3 x b a f)

theorem make3_spec (x a b : ℕ) (f : Triple → Prog) (v : ℕ → ℕ) :
    ∃ z, readTriple v z = triple (v x) (v a) (v b) ∧
      (make3 x a b f).run v = (f z).run v ∧
      (make3 x a b f).cost v = 2 + (f z).cost v := by
  by_cases h : v a > v b
  · by_cases hi : v x > v a
    · refine ⟨⟨x,a,b,true⟩,?_⟩
      simp [triple, readTriple, make3, insert3, greater_run, greater_cost, h, hi, ← Nat.add_assoc]
    · refine ⟨⟨a,x,b,false⟩,?_⟩
      simp [triple, readTriple, make3, insert3, greater_run, greater_cost, h, hi, ← Nat.add_assoc]
  · by_cases hi : v x > v b
    · refine ⟨⟨x,b,a,true⟩,?_⟩
      simp [triple, readTriple, make3, insert3, greater_run, greater_cost, h, hi, ← Nat.add_assoc]
    · refine ⟨⟨b,x,a,false⟩,?_⟩
      simp [triple, readTriple, make3, insert3, greater_run, greater_cost, h, hi, ← Nat.add_assoc]

def insert7 (x root hi lo : ℕ) (other : Triple) : Prog :=
  greater x hi
    (greater x root
      (.pure (node x (asTriple ⟨root,hi,lo,true⟩) (asTriple other)))
      (.pure (node root (asTriple ⟨x,hi,lo,true⟩) (asTriple other))))
    (.pure (node root (asTriple ⟨hi,x,lo,false⟩) (asTriple other)))

def down (x : ℕ) (a b : Triple) : Prog :=
  let left := insert7 x a.root a.first a.other b
  if a.known then left else
    greater a.first a.other left (insert7 x a.root a.other a.first b)

def join (x : ℕ) (a b : Triple) : Prog :=
  greater a.root b.root (down x a b) (down x b a)

/-- Labels 0,1,2,3,4,5,6 in breadth-first order. -/
def program : Prog :=
  make3 1 3 4 fun a => make3 2 5 6 fun b => join 0 a b

theorem down_spec (x : ℕ) (a b : Triple) (v : ℕ → ℕ) :
    let z := descend (v x) (readTriple v a) (readTriple v b)
    readTree v ((down x a b).run v) = asTree z ∧
    5 + (down x a b).cost v = z.comparisons := by
  cases h : a.known <;> by_cases he : v a.first > v a.other <;>
    simp [down, descend, insert7, greater_run, greater_cost, readTriple, h, he,
      Prog.run, Prog.cost] <;>
    split <;> (try split) <;> simp [asTree, asTriple, readTree, leaf]

theorem join_spec (x : ℕ) (a b : Triple) (v : ℕ → ℕ) :
    let z := if (readTriple v a).root > (readTriple v b).root
      then descend (v x) (readTriple v a) (readTriple v b)
      else descend (v x) (readTriple v b) (readTriple v a)
    readTree v ((join x a b).run v) = asTree z ∧
    4 + (join x a b).cost v = z.comparisons := by
  change readTree v ((join x a b).run v) = _ ∧ 4 + (join x a b).cost v = _
  rw [join, greater_run, greater_cost]
  change readTree v (if v a.root > v b.root then _ else _) =
    asTree (if v a.root > v b.root then _ else _) ∧ _
  by_cases e : v a.root > v b.root
  · have h : (readTriple v a).root > (readTriple v b).root := e
    simp only [h, e, ite_true, ← Nat.add_assoc]
    exact down_spec x a b v
  · have h : ¬(readTriple v a).root > (readTriple v b).root := e
    simp only [h, e, ite_false, ← Nat.add_assoc]
    exact down_spec x b a v

theorem simulation (v : ℕ → ℕ) :
    let z := build [v 0,v 1,v 2,v 3,v 4,v 5,v 6]
    readTree v (program.run v) = asTree z ∧ program.cost v = z.comparisons := by
  obtain ⟨a,ea,ra,ca⟩ := make3_spec 1 3 4 (fun a => make3 2 5 6 (join 0 a)) v
  obtain ⟨b,eb,rb,cb⟩ := make3_spec 2 5 6 (join 0 a) v
  dsimp only [program]
  rw [ra,rb,ca,cb,← Nat.add_assoc,build,← ea,← eb]
  exact join_spec 0 a b v

def template : Tree := node 0 (node 1 (leaf 2) (leaf 3)) (node 4 (leaf 5) (leaf 6))

/-- Check all terminal permutations and even unreachable comparison labels.
This structural recursion does not enumerate valuations. -/
private def closed : Prog → Bool
  | .pure t => decide (t.keys.Perm [0,1,2,3,4,5,6])
  | .cmp x y yes no => decide (x < 7 ∧ y < 7) && closed yes && closed no

private theorem closed_spec (p : Prog) (v : ℕ → ℕ) (h : closed p = true) :
    (p.run v).keys.Perm template.keys ∧ p.Uses v template.keys := by
  induction p with
  | pure t =>
    rw [closed, decide_eq_true_eq] at h
    exact ⟨h, trivial⟩
  | cmp x y yes no hy hn =>
    simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at h
    have hx : x ∈ template.keys := List.mem_range.mpr h.1.1.1
    have ht : y ∈ template.keys := List.mem_range.mpr h.1.1.2
    rw [Prog.run, Prog.Uses]
    split
    · exact ⟨(hy h.1.2).1,hx,ht,(hy h.1.2).2⟩
    · exact ⟨(hn h.2).1,hx,ht,(hn h.2).2⟩

set_option maxHeartbeats 1000000 in
private theorem safe : closed program = true := by decide +kernel

theorem seven_good : Good 7 template program := by
  intro σ
  have hs : readTree (value σ) (program.run (value σ)) = asTree (build (row σ)) :=
    (simulation (value σ)).1
  have hh := valid_tree (inputs_sound _ (row_mem σ)).1
  have ck := closed_spec program (value σ) safe
  refine ⟨?_,ck.1,?_,ck.2⟩
  · rw [← read_shape (value σ),hs]
    rfl
  · apply heap_of_read
    rw [hs]
    exact hh

theorem rank_cost (σ : Ranks 7) :
    program.cost (value σ) = (build (row σ)).comparisons :=
  (simulation (value σ)).2

theorem sum_cost : ∑ σ : Ranks 7, program.cost (value σ) = 35760 := by
  calc
    _ = ∑ σ : Ranks 7, (build (row σ)).comparisons :=
      sum_congr rfl (fun σ _ => rank_cost σ)
    _ = totalCost := sum_rows (fun w => (build w).comparisons)
    _ = 35760 := exactLaw.2.2

theorem mean_seven : mean 7 program = 149/21 := by
  have q : ∑ σ : Ranks 7, (program.cost (value σ) : ℝ) = 35760 := by
    exact_mod_cast sum_cost
  rw [mean, q, card_seven]
  norm_num

theorem admissible : AdmissibleAt 7 program := by
  have hp : Perfect 3 template :=
    .step (.step (.step .zero .zero) (.step .zero .zero))
      (.step (.step .zero .zero) (.step .zero .zero))
  have c : ∀ {h s}, Perfect h s → Complete h s := by
    intro h s hs
    induction hs with
    | zero => exact .zero
    | step _ hr ih _ => exact .left ih hr
  have fit : Fits 7 template := by
    have e : template.keys = List.range 7 := rfl
    rw [Fits, e]
    exact ⟨List.nodup_range, fun _ hi => List.mem_range.mp hi⟩
  exact ⟨3,template,c hp,fit,rfl,seven_good⟩

/-- A label-safe comparison program with the exact uniform mean of MR on seven keys. -/
theorem program_exists : ∃ p, AdmissibleAt 7 p ∧ mean 7 p = 149/21 :=
  ⟨program,admissible,mean_seven⟩

theorem optCost_seven : optCost 7 ≤ 149/21 :=
  (optCost_le admissible).trans_eq mean_seven

end HeapBounds.Seven
#print axioms HeapBounds.Seven.program_exists
#print axioms HeapBounds.Seven.optCost_seven
