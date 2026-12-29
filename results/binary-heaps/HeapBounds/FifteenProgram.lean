import HeapBounds.Program
import HeapBounds.FifteenProof
import HeapBounds.ReadyFees

/-!
# A marked ordinary fifteen-key program

The continuation receives a tree of original labels and its actual
output code. Two sevens are built before comparing their roots. Both
stored directions are respected during descent. The first failed
comparison stops the ascent.
-/
namespace HeapBounds.OrdinaryFifteen
open HeapBounds.Seven HeapBounds.Tree HeapBounds.Inventory.Lower
open HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation
open Finset
noncomputable section

/-- Construct a seven and keep the direction bits for its continuation. -/
def put7 (x hi lo : ℕ) (a b : Triple) (k : Block → Prog) :=
  let c := 6 + (!a.known).toNat
  greater x hi
    (greater x a.root
      (k ⟨x,⟨a.root,hi,lo,true⟩,b,true,c+1⟩)
      (k ⟨a.root,⟨x,hi,lo,true⟩,b,false,c+1⟩))
    (k ⟨a.root,⟨hi,x,lo,false⟩,b,false,c⟩)

def down7 (x : ℕ) (a b : Triple) (k : Block → Prog) :=
  let keep := put7 x a.first a.other a b k
  if a.known then keep else
    greater a.first a.other keep (put7 x a.other a.first a b k)

def fill7 (x l r a b c d : ℕ) (k : Block → Prog) : Prog :=
  make3 l a b fun u => make3 r c d fun z =>
    greater u.root z.root (down7 x u z k) (down7 x z u k)

theorem down7_spec (x : ℕ) (a b : Triple) (k : Block → Prog) (v : ℕ → ℕ) :
    ∃ t, liftBlock v t = descend (v x) (readTriple v a) (readTriple v b) ∧
      (down7 x a b k).run v = (k t).run v ∧
      5 + (down7 x a b k).cost v = t.comparisons + (k t).cost v := by
  cases ha : a.known <;> by_cases first : v a.first > v a.other <;>
    simp only [down7,put7,greater_run,greater_cost,descend,readTriple,ha,
      first,Bool.or_true,Bool.or_false,decide_true,decide_false,
      Bool.false_eq_true,ite_false,ite_true]
  all_goals
    split <;> (try split)
    all_goals
      refine ⟨_,?_,rfl,?_⟩
      · rfl
      · simp [← Nat.add_assoc]

theorem fill7_spec (x l r a b c d : ℕ) (k : Block → Prog) (v : ℕ → ℕ) :
    ∃ t, liftBlock v t = build [v x,v l,v r,v a,v b,v c,v d] ∧
      (fill7 x l r a b c d k).run v = (k t).run v ∧
      (fill7 x l r a b c d k).cost v = t.comparisons + (k t).cost v := by
  obtain ⟨u,eu,ru,cu⟩ := make3_spec l a b (fun u => make3 r c d fun z =>
    greater u.root z.root (down7 x u z k) (down7 x z u k)) v
  obtain ⟨z,ez,rz,cz⟩ := make3_spec r c d (fun z =>
    greater u.root z.root (down7 x u z k) (down7 x z u k)) v
  rw [fill7,ru,cu,rz,cz,build,← eu,← ez,greater_run,greater_cost]
  by_cases yes : v u.root > v z.root
  · have e : (readTriple v u).root > (readTriple v z).root := yes
    simp only [e,yes,ite_true,← Nat.add_assoc]
    exact down7_spec x u z k v
  · have e : ¬(readTriple v u).root > (readTriple v z).root := yes
    simp only [e,yes,ite_false,← Nat.add_assoc]
    exact down7_spec x z u k v

abbrev Sink := ℕ → Tree → Prog

def place (x : ℕ) (w u z : Block) (k : Sink) : Prog :=
  let normal := k (uCode (kind z) (kind u)) (node w.root (asTree z) (asTree u))
  if z.known then
    greater x w.root
      (k (dCode (kind z) (kind u))
        (node x (asTree {z with root := w.root}) (asTree u))) normal
  else normal

def down15 (x : ℕ) (w u : Block) (k : Sink) : Prog :=
  let keep := down7 x w.first w.other (place x w u · k)
  if w.known then keep else
    greater w.first.root w.other.root keep (down7 x w.other w.first (place x w u · k))

def fill15 (x : ℕ) (a b : Block) (k : Sink) : Prog :=
  greater a.root b.root (down15 x a b k) (down15 x b a k)

def group (k : Sink) : Prog :=
  fill7 1 2 3 4 5 6 7 fun a =>
  fill7 8 9 10 11 12 13 14 fun b =>
  fill15 0 a b k

def top (x : ℕ) (w u z : Block) :=
  if z.known && decide (x > w.root) then
    node x (asTree {z with root := w.root}) (asTree u)
  else node w.root (asTree z) (asTree u)

def label (x : ℕ) (w u z : Block) :=
  if z.known && decide (x > w.root) then dCode (kind z) (kind u)
  else uCode (kind z) (kind u)

def result (x : ℕ) (w u : Block) :=
  let first := w.known || decide (w.first.root > w.other.root)
  let a := if first then w.first else w.other
  let b := if first then w.other else w.first
  top x w u (descend x a b)

def output (x : ℕ) (a b : Block) :=
  if a.root > b.root then result x a b else result x b a

theorem place_spec (x : ℕ) (w u z : Block) (k : Sink) (v : ℕ → ℕ) :
    let a := liftBlock v w
    let b := liftBlock v u
    let y := liftBlock v z
    let p := label (v x) a b y
    ∃ t, readTree v t = top (v x) a b y ∧
      (place x w u z k).run v = (k p t).run v ∧
      (place x w u z k).cost v = z.known.toNat + (k p t).cost v := by
  cases hz : z.known <;> by_cases test : v x > v w.root <;>
    simp only [place,greater_run,greater_cost,top,label,liftBlock,kind,hz,test,
      Bool.true_and,Bool.false_and,Bool.false_eq_true,decide_true,decide_false,
      ite_false,ite_true,Bool.toNat_true,Bool.toNat_false,zero_add]
  all_goals
    first
    | exact ⟨node w.root (asTree z) (asTree u),rfl,rfl,rfl⟩
    | exact ⟨node x (asTree {z with root := w.root}) (asTree u),rfl,rfl,rfl⟩

theorem chosen_spec (x : ℕ) (w u : Block) (a b : Triple) (k : Sink) (v : ℕ → ℕ) :
    let p := down7 x a b (place x w u · k)
    let y := descend (v x) (readTriple v a) (readTriple v b)
    let r := liftBlock v w
    let s := liftBlock v u
    let m := label (v x) r s y
    ∃ t, readTree v t = top (v x) r s y ∧ p.run v = (k m t).run v ∧
      p.cost v = (y.comparisons - 5) + y.known.toNat + (k m t).cost v := by
  obtain ⟨z,ez,rz,cz⟩ := down7_spec x a b (place x w u · k) v
  obtain ⟨t,et,rt,ct⟩ := place_spec x w u z k v
  dsimp only
  rw [← ez,rz,rt]
  refine ⟨t,et,rfl,?_⟩
  have ge : 5 ≤ z.comparisons := by
    change 5 ≤ (liftBlock v z).comparisons
    rw [ez]
    unfold descend
    dsimp only
    split_ifs <;> simp <;> omega
  rw [ct] at cz
  change _ = z.comparisons - 5 + z.known.toNat + _
  omega

theorem down15_spec (x : ℕ) (w u : Block) (k : Sink) (v : ℕ → ℕ) :
    let a := liftBlock v w
    let b := liftBlock v u
    let m := parent (v x) a b
    ∃ t, readTree v t = result (v x) a b ∧
      (down15 x w u k).run v = (k m t).run v ∧
      (down15 x w u k).cost v = descendCharge (v x) a + (k m t).cost v := by
  have l := chosen_spec x w u w.first w.other k v
  have r := chosen_spec x w u w.other w.first k v
  cases hw : w.known <;> by_cases test : v w.first.root > v w.other.root <;>
    simp only [down15,greater_run,greater_cost,result,parent,descendCharge,
      liftBlock,liftTriple,hw,test,Bool.true_or,Bool.false_or,decide_true,decide_false,
      Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false,
      Bool.toNat_true,Bool.toNat_false,zero_add,Nat.add_assoc,Nat.add_left_cancel_iff] at l r ⊢
  all_goals first | exact l | exact r

def price (x : ℕ) (a b : Block) :=
  1 + pathCharge (marks a) (marks b) (observe x a b)

def tag (x : ℕ) (a b : Block) :=
  code (marks a) (marks b) (observe x a b)

theorem fill15_spec (x : ℕ) (a b : Block) (k : Sink) (v : ℕ → ℕ) :
    let w := liftBlock v a
    let u := liftBlock v b
    let m := tag (v x) w u
    ∃ t, readTree v t = output (v x) w u ∧
      (fill15 x a b k).run v = (k m t).run v ∧
      (fill15 x a b k).cost v = price (v x) w u + (k m t).cost v := by
  dsimp only
  rw [fill15,greater_run,greater_cost,output,tag,observed_code,price,observed_charge]
  by_cases h : v a.root > v b.root
  · have ha : (liftBlock v a).root > (liftBlock v b).root := h
    obtain ⟨t,ht,hr,hc⟩ := down15_spec x a b k v
    refine ⟨t,?_⟩
    simp only [h,ha,ite_true,ht,hr,hc,Nat.add_assoc,and_self]
  · have ha : ¬(liftBlock v a).root > (liftBlock v b).root := h
    obtain ⟨t,ht,hr,hc⟩ := down15_spec x b a k v
    refine ⟨t,?_⟩
    simp only [h,ha,ite_false,ht,hr,hc,Nat.add_assoc,and_self]

def firstSeven (v : ℕ → ℕ) := build [v 1,v 2,v 3,v 4,v 5,v 6,v 7]
def otherSeven (v : ℕ → ℕ) := build [v 8,v 9,v 10,v 11,v 12,v 13,v 14]

def total (x : ℕ) (a b : Block) := a.comparisons + b.comparisons + price x a b

theorem group_spec (k : Sink) (v : ℕ → ℕ) :
    let a := firstSeven v
    let b := otherSeven v
    let m := tag (v 0) a b
    ∃ t, readTree v t = output (v 0) a b ∧
      (group k).run v = (k m t).run v ∧
      (group k).cost v = total (v 0) a b + (k m t).cost v := by
  obtain ⟨a,ea,ra,ca⟩ := fill7_spec 1 2 3 4 5 6 7
    (fun a => fill7 8 9 10 11 12 13 14 (fun b => fill15 0 a b k)) v
  obtain ⟨b,eb,rb,cb⟩ := fill7_spec 8 9 10 11 12 13 14 (fun b => fill15 0 a b k) v
  obtain ⟨t,et,rt,ct⟩ := fill15_spec 0 a b k v
  refine ⟨t,?_⟩
  simp only [firstSeven,otherSeven,← ea,← eb,group,ra,rb,ca,cb,rt,ct,et,total,Nat.add_assoc]
  exact ⟨trivial,trivial,rfl⟩

theorem keys_tree (z : Block) : (asTree z).keys = z.keys := rfl

theorem pair_heap {x : ℕ} {a b : Block} (ha : a.valid) (hb : b.valid)
    (ra : a.root ≤ x) (rb : b.root ≤ x) :
    (node x (asTree a) (asTree b)).Heap id := by
  have all (u : Block) (v : u.valid) (r : u.root ≤ x) :
      ∀ i ∈ (asTree u).keys, i ≤ x := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact r
    · exact ((valid_tree v).2.2 i hi).trans r
  refine ⟨valid_tree ha,valid_tree hb,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · exact all a ha ra i hi
  · exact all b hb rb i hi

/-- The exchange with the seven root changes no mark. -/
theorem follow_sound {x : ℕ} {w u : Block} {a b : Triple}
    (ha : a.valid) (hb : b.valid) (hu : u.valid)
    (hw : w.root > u.root) (h : a.root > b.root) (hr : w.root > a.root)
    (hne : a.first ≠ a.other) (hx : x ∉ a.keys)
    (hs : (a.keys ++ b.keys).Perm (w.first.keys ++ w.other.keys)) :
    let t := top x w u (descend x a b)
    t.Heap id ∧ t.keys.Perm (x :: (w.keys ++ u.keys)) := by
  let z := descend x a b
  have valid : z.valid := descend_valid x a b ha hb h hne hx
  have perm : z.keys.Perm (x :: (w.first.keys ++ w.other.keys)) :=
    (descend_perm _ _ _).trans (hs.cons x)
  have ret : z.known = true → z.root = x ∧ z.first.root = a.root ∧ z.other = b := by
    unfold z descend
    dsimp only
    split_ifs <;> simp
  have low : z.known = false → z.root = a.root := by
    unfold z descend
    dsimp only
    split_ifs <;> simp
  change (top x w u z).Heap id ∧ (top x w u z).keys.Perm _
  rw [top]
  split
  · rename_i high
    obtain ⟨yes,up⟩ := Bool.and_eq_true_iff.mp high
    have big : x > w.root := of_decide_eq_true up
    obtain ⟨rx,fl,oth⟩ := ret yes
    have good : ({z with root := w.root} : Block).valid := by
      simp only [Block.valid] at valid ⊢
      exact ⟨by rw [fl];exact hr,by rw [oth]; omega,valid.2.2⟩
    refine ⟨pair_heap good hu big.le (by omega),?_⟩
    rw [Block.keys,rx] at perm
    have p := List.Perm.cons_inv perm
    exact ((p.cons w.root).append_right u.keys).cons x
  · rename_i notHigh
    have le : z.root ≤ w.root := by
      cases hz : z.known
      · rw [low hz]; exact hr.le
      · rw [(ret hz).1]
        simpa [hz] using notHigh
    refine ⟨pair_heap valid hu le hw.le,?_⟩
    exact ((perm.append_right u.keys).cons w.root).trans (List.Perm.swap _ _ _)

theorem result_sound (x : ℕ) (w u : Block) (hw : w.valid) (hu : u.valid)
    (win : w.root > u.root) (nd : (x :: w.keys).Nodup) :
    (result x w u).Heap id ∧
    (result x w u).keys.Perm (x :: (w.keys ++ u.keys)) := by
  have hx := (List.nodup_cons.mp nd).1
  obtain ⟨df,ds,n⟩ := List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have roots := n w.first.root (by simp [Triple.keys]) w.other.root (by simp [Triple.keys])
  simp [Triple.keys] at df ds
  simp only [Block.keys,List.mem_cons,List.mem_append,not_or] at hx
  unfold result
  dsimp only
  split
  · rename_i good
    have first : w.first.root > w.other.root :=
      (Bool.or_eq_true_iff.mp good).elim (fun h => (hw.2.2.2.2 h).1) of_decide_eq_true
    exact follow_sound hw.2.2.1 hw.2.2.2.1 hu win first hw.1 df.2 hx.2.1 .rfl
  · rename_i bad
    have second : w.other.root > w.first.root := by
      simp at bad
      omega
    exact follow_sound hw.2.2.2.1 hw.2.2.1 hu win second hw.2.1 ds.2 hx.2.2 List.perm_append_comm

theorem output_sound (x : ℕ) (a b : Block) (ha : a.valid) (hb : b.valid)
    (nd : (x :: (a.keys ++ b.keys)).Nodup) :
    (output x a b).Heap id ∧
    (output x a b).keys.Perm (x :: (a.keys ++ b.keys)) := by
  obtain ⟨hx,ds⟩ := List.nodup_cons.mp nd
  obtain ⟨da,db,n⟩ := List.nodup_append.mp ds
  have roots := n a.root (by simp [Block.keys]) b.root (by simp [Block.keys])
  simp only [List.mem_append,not_or] at hx
  unfold output
  split
  · rename_i h
    exact result_sound x a b ha hb h (List.nodup_cons.mpr ⟨hx.1,da⟩)
  · obtain ⟨heap,perm⟩ := result_sound x b a hb ha (by omega)
      (List.nodup_cons.mpr ⟨hx.2,db⟩)
    exact ⟨heap,perm.trans (List.perm_append_comm.cons x)⟩

def shape7 (i : ℕ) : Tree :=
  node i (node (i+1) (leaf (i+2)) (leaf (i+3))) (node (i+4) (leaf (i+5)) (leaf (i+6)))

def shape15 : Tree := node 0 (shape7 1) (shape7 8)

theorem shape_keys : shape15.keys = List.range 15 := rfl

theorem shape_perfect : Perfect 4 shape15 := by
  have p (i : ℕ) : Perfect 3 (shape7 i) :=
    .step (.step (.step .zero .zero) (.step .zero .zero))
      (.step (.step .zero .zero) (.step .zero .zero))
  exact .step (p 1) (p 8)

theorem output_shape (x : ℕ) (a b : Block) :
    (output x a b).shape = shape15.shape := by
  unfold output result top
  dsimp only
  split_ifs <;> rfl

/-- Renaming is applied also to branches which no permutation can reach.
It fixes every input position. -/
def narrow (i : ℕ) := i % 15

theorem narrow_in (i : ℕ) : narrow i ∈ shape15.keys := by
  rw [shape_keys,List.mem_range]
  exact Nat.mod_lt _ (by decide)

theorem rename (p : Prog) (v : ℕ → ℕ) :
    (p.relabel narrow).run v = (p.run (v ∘ narrow)).relabel narrow ∧
    (p.relabel narrow).cost v = p.cost (v ∘ narrow) ∧
    (p.relabel narrow).Uses v shape15.keys := by
  induction p with
  | pure t => exact ⟨rfl,rfl,trivial⟩
  | cmp i j a b ha hb =>
    by_cases h : v (narrow i) ≥ v (narrow j) <;>
      simp [Prog.relabel,Prog.run,Prog.cost,Prog.Uses,h,ha,hb,narrow_in]

theorem read_rename (v : ℕ → ℕ) (t : Tree) :
    readTree v (t.relabel narrow) = readTree (v ∘ narrow) t := by
  induction t <;> simp_all [Tree.relabel,readTree]

def plain : Prog := group (fun _ t => .pure t)
def program : Prog := plain.relabel narrow

theorem simulate (v : ℕ → ℕ) :
    let w := v ∘ narrow
    let a := firstSeven w
    let b := otherSeven w
    readTree v (program.run v) = output (w 0) a b ∧
    program.cost v = total (w 0) a b ∧ program.Uses v shape15.keys ∧
    ∀ i ∈ (program.run v).keys, i ∈ shape15.keys := by
  obtain ⟨t,et,rt,ct⟩ := group_spec (fun _ u => .pure u) (v ∘ narrow)
  obtain ⟨r,c,u⟩ := rename plain v
  unfold program
  rw [r,c,read_rename]
  refine ⟨?_,?_,u,?_⟩
  · rw [plain,rt]; exact et
  · rw [plain,ct,Prog.cost,Nat.add_zero]
  · rw [Tree.relabel_keys]
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact narrow_in j

theorem value_inj (σ : Ranks 15) :
    ∀ i ∈ shape15.keys, ∀ j ∈ shape15.keys, value σ i = value σ j → i = j := by
  rw [shape_keys]
  intro i hi j hj e
  rw [value,dite_eq_left (List.mem_range.mp hi),value,dite_eq_left (List.mem_range.mp hj)] at e
  exact congrArg Fin.val (σ.injective (Fin.ext e))

theorem restore (σ : Ranks 15) {u : Tree} (inside : ∀ i ∈ u.keys, i ∈ shape15.keys)
    (perm : (readTree (value σ) u).keys.Perm (shape15.keys.map (value σ))) :
    u.keys.Perm shape15.keys := by
  let inv := fun y : ℕ => (σ.symm ⟨y%15,Nat.mod_lt _ (by decide)⟩).val
  have cancel (l : List ℕ) (h : ∀ i ∈ l, i ∈ shape15.keys) :
      (l.map (value σ)).map inv = l := by
    rw [List.map_map]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro i hi
    have lt : i < 15 := List.mem_range.mp (show i ∈ List.range 15 from h i hi)
    change inv (value σ i) = _
    rw [value,dite_eq_left lt]
    have f : (⟨(σ ⟨i,lt⟩).val%15,Nat.mod_lt _ (by decide)⟩ : Fin 15) = σ ⟨i,lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    simp [inv,f]
  rw [read_keys] at perm
  have e := perm.map inv
  rw [cancel _ inside,cancel _ (fun _ h => h)] at e
  exact e

theorem values_sound (σ : Ranks 15) :
    let w := value σ ∘ narrow
    let t := output (w 0) (firstSeven w) (otherSeven w)
    t.Heap id ∧ t.keys.Perm (shape15.keys.map (value σ)) := by
  let w := value σ ∘ narrow
  let l := [w 1,w 2,w 3,w 4,w 5,w 6,w 7]
  let r := [w 8,w 9,w 10,w 11,w 12,w 13,w 14]
  have nd : (w 0 :: (l ++ r)).Nodup :=
    List.Nodup.map_on (value_inj σ) (show shape15.keys.Nodup from (by rw [shape_keys]; exact List.nodup_range))
  have pair := List.nodup_append.mp (List.nodup_cons.mp nd).2
  have left : (firstSeven w).valid ∧ (firstSeven w).keys.Perm l :=
    build_sound _ _ _ _ _ _ _ pair.1
  have right : (otherSeven w).valid ∧ (otherSeven w).keys.Perm r :=
    build_sound _ _ _ _ _ _ _ pair.2.1
  have perm := (left.2.append right.2).cons (w 0)
  obtain ⟨hh,hp⟩ := output_sound (w 0) _ _ left.1 right.1 (perm.symm.nodup nd)
  exact ⟨hh,hp.trans perm⟩

theorem good : Good 15 shape15 program := by
  intro σ
  obtain ⟨eq,_,safe,inside⟩ := simulate (value σ)
  obtain ⟨heap,perm⟩ := values_sound σ
  refine ⟨?_,restore σ inside ?_,heap_of_read _ _ ?_,safe⟩
  · rw [← read_shape (value σ),eq]
    exact output_shape _ _ _
  · rw [eq]
    exact perm
  · rw [eq]
    exact heap

theorem admissible : AdmissibleAt 15 program := by
  have c : ∀ {h s}, Perfect h s → Complete h s := by
    intro h s hs
    induction hs with
    | zero => exact .zero
    | step _ hr ih _ => exact .left ih hr
  have fit : Fits 15 shape15 := by
    rw [Fits,shape_keys]
    exact ⟨List.nodup_range,fun _ hi => List.mem_range.mp hi⟩
  exact ⟨4,shape15,c shape_perfect,fit,rfl,good⟩

private theorem lift_three {g : ℕ → ℕ} (hg : StrictMono g) (x l r : ℕ) :
    liftTriple g (triple x l r) = triple (g x) (g l) (g r) := by
  simp only [triple,gt_iff_lt,hg.lt_iff_lt,← apply_ite g]
  split_ifs <;> rfl

private theorem lift_down {g : ℕ → ℕ} (hg : StrictMono g) (x : ℕ) (a b : Triple) :
    liftBlock g (descend x a b) = descend (g x) (liftTriple g a) (liftTriple g b) := by
  simp only [descend,liftTriple,gt_iff_lt,hg.lt_iff_lt,← apply_ite g]
  split_ifs <;> rfl

theorem lift_seven {g : ℕ → ℕ} (hg : StrictMono g) (x l r a b c d : ℕ) :
    liftBlock g (build [x,l,r,a,b,c,d]) = build [g x,g l,g r,g a,g b,g c,g d] := by
  rw [build,build,← lift_three hg,← lift_three hg]
  simp only [show ∀ t, (liftTriple g t).root = g t.root from fun _ => rfl,gt_iff_lt,hg.lt_iff_lt]
  split <;> exact lift_down hg _ _ _

def extend7 (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (i : ℕ) :=
  if i < 7 then localAmbient q e i else 15 + i

theorem extend_mono (q : Ranks 15) (e : Fin 7 ↪ Fin 15) : StrictMono (extend7 q e) := by
  intro x y h
  unfold extend7 localAmbient
  split_ifs with hx hy
  · apply Nat.lt_of_not_ge
    intro hge
    have eq := (compress_le e q ((compress e q).symm ⟨y,hy⟩)
      ((compress e q).symm ⟨x,hx⟩)).mpr hge
    simp only [Equiv.apply_symm_apply,Fin.le_def] at eq
    exact h.not_ge eq
  · exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)
  · omega
  · omega

private theorem agree_block (t : Block) (f g : ℕ → ℕ) (h : ∀ i ∈ t.keys, f i = g i) :
    liftBlock f t = liftBlock g t := by
  have z := h t.root (by simp [Block.keys])
  have a := h t.first.root (by simp [Block.keys,Triple.keys])
  have b := h t.first.first (by simp [Block.keys,Triple.keys])
  have c := h t.first.other (by simp [Block.keys,Triple.keys])
  have d := h t.other.root (by simp [Block.keys,Triple.keys])
  have e := h t.other.first (by simp [Block.keys,Triple.keys])
  have f' := h t.other.other (by simp [Block.keys,Triple.keys])
  simp only [liftBlock,liftTriple,z,a,b,c,d,e,f']

theorem ambient_seven (q : Ranks 15) (e : Fin 7 ↪ Fin 15) :
    localBlock q e = build [(q (e 0)).val,(q (e 1)).val,(q (e 2)).val,
      (q (e 3)).val,(q (e 4)).val,(q (e 5)).val,(q (e 6)).val] := by
  let p := compress e q
  have eq : localBlock q e = liftBlock (extend7 q e) (build (array p)) := by
    apply agree_block
    intro i hi
    have h := array_mem p
    have lt := List.mem_range.mp (((inputs_exact _).mp h).mem_iff.mp
      ((inputs_sound _ h).2.mem_iff.mp hi))
    exact (ite_eq_left lt).symm
  have at_pos (j : Fin 7) : extend7 q e (p j).val = (q (e j)).val := by
    simp [extend7,localAmbient,p]
  have row_eq : array p =
      [(p 0).val,(p 1).val,(p 2).val,(p 3).val,(p 4).val,(p 5).val,(p 6).val] := rfl
  rw [eq,row_eq,lift_seven (extend_mono q e)]
  simp only [at_pos]

theorem first_local (σ : Ranks 15) :
    firstSeven (value σ ∘ narrow) = localBlock σ left7 := by
  rw [ambient_seven]
  rfl

theorem other_local (σ : Ranks 15) :
    otherSeven (value σ ∘ narrow) = localBlock σ right7 := by
  rw [ambient_seven]
  rfl

theorem marked (σ : Ranks 15) (k : Sink) :
    let a := localBlock σ left7
    let b := localBlock σ right7
    let x := (σ 0).val
    ∃ t, readTree (value σ ∘ narrow) t = output x a b ∧
      (group k).run (value σ ∘ narrow) = (k (tag x a b) t).run (value σ ∘ narrow) ∧
      (group k).cost (value σ ∘ narrow) = total x a b +
        (k (tag x a b) t).cost (value σ ∘ narrow) := by
  have z := group_spec k (value σ ∘ narrow)
  dsimp only at z
  rw [first_local,other_local] at z
  exact z

theorem cost (σ : Ranks 15) :
    (program.cost (value σ) : ℝ) =
      (localCost (compress left7 σ) : ℝ) + (localCost (compress right7 σ) : ℝ) + 1 +
        localTest feeTest σ := by
  have h := (simulate (value σ)).2.1
  rw [first_local,other_local] at h
  rw [h,total,price]
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc]
  rfl

open HeapBounds.Inventory

def winFee (σ : Ranks 7) := winnerFee (kind (build (array σ)))

theorem winFee_flag (σ : Ranks 7) :
    winFee σ = 8/3 - flag 0 σ - flag 1 σ + flag 2 σ + (1/2) * flag 3 σ := by
  simp only [winFee,flag,beq_iff_eq,winnerFee]
  generalize kind (build (array σ)) = i
  rcases lt_or_ge i 4 with lt|ge
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num
  · split_ifs <;> first | omega | ring

theorem winFee_sum : ∑ σ, winFee σ = 15600 := by
  have h := Seven.exactLaw.2.1
  simp only [List.cons.injEq] at h
  simp only [winFee_flag,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_flag,
    sum_const,card_univ,rank_card,nsmul_eq_mul]
  norm_num [h.1,h.2.1,h.2.2.1,h.2.2.2.1]

theorem winFee_mean (e : Fin 7 ↪ Fin 15) :
    avg (k := 4) (fun σ => winFee (compress e σ)) = 65/21 := by
  unfold avg
  have h := uniform_restriction e winFee (fun σ => winFee (compress e σ))
    (fun σ τ h => congrArg winFee (compress_unique e σ τ h))
  rw [winFee_sum,rank_card] at h
  refine h.trans ?_
  norm_num

theorem fee_local (σ : Ranks 15) :
    localTest (resample feeTest) σ =
      (1/2) * (winFee (compress left7 σ) + winFee (compress right7 σ)) := by
  have honest (e : Fin 7 ↪ Fin 15) : Honest (marks (localBlock σ e)) := by
    have h := (inputs_sound _ (array_mem (compress e σ))).1
    exact fun u => (h.2.2.2.2 u).2
  change trial (marks (localBlock σ left7)) (marks (localBlock σ right7)) _ = _
  rw [fee_law _ _ (honest _) (honest _),pairFee]
  change (winFee _ + winFee _) / 2 = _
  ring

/-- This average refers to a fixed pair of sevens. It includes held
types as ordinary blocks and is separate from the adaptive quotas. -/
theorem mean_path : avg (k := 4) (localTest feeTest) = 65/21 := by
  have e : avg (k := 4) (localTest feeTest) =
      avg (k := 4) (localTest (resample feeTest)) :=
    congrArg (· / (Fintype.card (Ranks 15) : ℝ)) (balance feeTest)
  let a : Sample 4 → ℝ := fun σ => winFee (compress left7 σ)
  let b : Sample 4 → ℝ := fun σ => winFee (compress right7 σ)
  have ha : avg a = 65/21 := winFee_mean left7
  have hb : avg b = 65/21 := winFee_mean right7
  have factor : localTest (resample feeTest) = (fun σ => (1/2 : ℝ) * (a σ + b σ)) :=
    funext fee_local
  rw [e,factor]
  exact (avg_scale (1/2) (fun σ => a σ + b σ)).trans (by rw [avg_add,ha,hb]; norm_num)

theorem mean_program : mean 15 program = 128/7 := by
  change avg (k := 4) (fun σ => (program.cost (value σ) : ℝ)) = _
  simp only [cost]
  rw [avg_add,mean_path,avg_add,avg_const,avg_add,localCost_average,localCost_average]
  norm_num

theorem exists_program : ∃ p, AdmissibleAt 15 p ∧ mean 15 p = 128/7 :=
  ⟨program,admissible,mean_program⟩

theorem optimum : optCost 15 ≤ 128/7 :=
  (optCost_le admissible).trans_eq mean_program

/-- The same program on arbitrary selected input coordinates, even when
the choice of coordinates was adaptive. This equality is pointwise. -/
theorem relabeled_cost {n : ℕ} (e : Fin 15 ↪ Fin n) (s : Ranks n) :
    (program.relabel (labelMap e)).cost (value s) = program.cost (value (compress e s)) := by
  let t := shape15.keys.map (labelMap e)
  have incl : ∀ i ∈ shape15.keys, labelMap e i ∈ t :=
    fun _ hi => List.mem_map.mpr ⟨_,hi,rfl⟩
  apply (program.relabel_path (good (compress e s)).2.2.2 incl ?_).2.1
  intro i hi j hj
  rw [shape_keys] at hi hj
  exact labelMap_order (fun a b => compress_le e s a b)
    (List.mem_range.mp hi) (List.mem_range.mp hj)

theorem site_cost {k i : ℕ} {a b : Fin (2^k)} (s : Sample k) (hi : i < 2^k/16)
    (ha : a.val < 2^k/8) (hb : b.val < 2^k/8) (hne : a ≠ b) :
    ((program.relabel (labelMap (sites hi ha hb hne))).cost (value s) : ℝ) =
      ((seven s a).comparisons : ℝ) + ((seven s b).comparisons : ℝ) + 1 +
      feeTest (marks (seven s a)) (marks (seven s b))
        (observe (value s (2^k/16+i-1)) (seven s a) (seven s b)) := by
  let e := sites hi ha hb hne
  rw [relabeled_cost,cost,sites_test s hi ha hb hne feeTest,
    seven_local s e left7 a ha (sites_left hi ha hb hne),
    seven_local s e right7 b hb (sites_right hi ha hb hne)]
  rfl

end
end HeapBounds.OrdinaryFifteen

#print axioms HeapBounds.OrdinaryFifteen.marked
#print axioms HeapBounds.OrdinaryFifteen.cost
#print axioms HeapBounds.OrdinaryFifteen.good
#print axioms HeapBounds.OrdinaryFifteen.mean_program
#print axioms HeapBounds.OrdinaryFifteen.exists_program
#print axioms HeapBounds.OrdinaryFifteen.optimum
#print axioms HeapBounds.OrdinaryFifteen.site_cost
