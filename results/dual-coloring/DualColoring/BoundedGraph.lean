import DualColoring.BoundedCore
import DualColoring.UniformCells
import DualColoring.UniformPeel
import DualColoring.UniformMatrix

/-!
# Graph preprocessing and the initial array of clique coefficients

Each reduction pass reads the old survivor list, filters it by current
degree, and retains a sublist. Local slots use two filters and a bounded
prefix. Each coefficient uses only the selected list of vertices, the
adjacency reader and a fold over scalar edge tags.
-/

namespace DualColoring.Uniform.Bounded
open Square Convolution

theorem rounds_fold (G : Graph) (V : List Nat) (r m : Nat) :
    (rounds G V r m).val = (List.range m).foldr
      (fun _ W => W.filter (fun u => decide (r ≤ G.degree W u))) V := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rounds, bind_val, tick_val, keepLarge_eq, ih, List.range_succ_eq_map, List.foldr_map,
      List.foldr_cons]

theorem reduce_fold (G : Graph) (n k : Nat) :
    (reduce G n k).val = (List.range n).foldr
      (fun _ W => W.filter (fun u => decide (n-k ≤ G.degree W u))) (List.range n) :=
  rounds_fold G _ _ _

theorem tagProd_fold (T : Ops) (z o : Nat) {G : Graph} {v N t : Nat}
    (J : Slots G v N t) (xs : Vec) (p : List Nat) :
    (tagProd T z o J xs p).val = p.foldr (fun i b =>
      alu T true (directTag T.q z N xs v (slotLeaf J i)).val b) o := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    simp only [tagProd, bind_val, tick_val, fetch_eq, ih, List.foldr_cons, slotLeaf]

theorem initCell_val (T : Ops) (z o : Nat) {G : Graph} {v N t : Nat}
    (J : Slots G v N t) (xs : Vec) (s : Mask) :
    (initCell T z o J xs s).val =
      if validCell J (positions t s) then (tagProd T z o J xs (positions t s)).val else z := by
  simp only [initCell, bind_val, tick_val, testCell_eq, walk_val, positions]
  rfl

theorem relabel_adj (G : Graph) (W : List Nat) (i j : Nat) :
    (G.relabel W).adj i j = G.adj (W[i]?.getD 0) (W[j]?.getD 0) := by
  change G.adj W[i]! W[j]! = _
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  rfl

theorem slots_points (G : Graph) {v N t : Nat} (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) :
    (makeSlots G hv ht hd).points =
      (G.earlierNeighbors v ++
        ((List.range v).filter (fun i => !G.complement.adj v i) ++
          (List.range (N-v)).map (fun i => v+i))).take t := rfl

theorem slots_active (G : Graph) {v N t : Nat} (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) :
    (makeSlots G hv ht hd).active = List.range (G.earlierNeighbors v).length := rfl

theorem directTag_val (q z N : Nat) (xs : Vec) (v u : Nat) :
    (directTag q z N xs v u).val =
      let j := (v*v-v)/2 + u
      if u < v ∧ v < N ∧ j < xs.size then xs[j]?.getD 0 % q else z := by
  dsimp only [directTag, tick_val]
  by_cases h : (v*v-v)/2 + u < xs.size
  · simp only [Array.getElem?_eq_getElem h, Option.map_some, Option.getD_some, h, and_true]
  · simp [h]

end DualColoring.Uniform.Bounded

namespace DualColoring.Uniform.Bounded
open Square Convolution

/-- The two endpoints of every graph query may be computed inside a
loop. The graph itself is represented by the data captured by its reader. -/
def Adj (Γ : Ctx) (G : Γ.X → Graph) : Prop :=
  ∀ (Δ : Ctx) (p : Ext Δ Γ) (i j : Δ.X → Nat),
    P Δ i → P Δ j → P Δ (fun y => (G (p.get y)).adj (i y) (j y))

variable {Γ Δ : Ctx} {G : Γ.X → Graph} {k N t v : Γ.X → Nat}

namespace Real
open Machine (Enc)

variable {α : Type} [Enc α] {l : Γ.X → List α}

theorem filter (hl : P Γ l) (hs : Small Γ (fun x => (l x).length)) (f : Γ.X → α → Bool)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α), P Δ a →
      (∀ y, a y ∈ l (p.get y)) → P Δ (fun y => f (p.get y) (a y))) :
    P Γ (fun x => (l x).filter (f x)) :=
  selectList hl hs f body

omit [Enc α] in
private theorem all_fold (p : α → Bool) (L : List α) :
    L.foldr (fun a b => p a && b) true = L.all p := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, List.all_cons, ih]

theorem all (hl : P Γ l) (hs : Small Γ (fun x => (l x).length)) (f : Γ.X → α → Bool)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α), P Δ a →
      (∀ y, a y ∈ l (p.get y)) → P Δ (fun y => f (p.get y) (a y))) :
    P Γ (fun x => (l x).all (f x)) := by
  refine (hl.foldr hs (bool Γ true) (fun x a b => f x a && b) ?_).eq
    (fun _ => all_fold _ _)
  intro Δ p a r ha hr mem
  exact (body Δ p a ha mem).and hr

end Real

theorem Adj.lift (h : Adj Γ G) (p : Ext Δ Γ) : Adj Δ (fun y => G (p.get y)) :=
  fun Θ q i j hi hj => h Θ (p.comp q) i j hi hj

private theorem reader {n i j : Γ.X → Nat} {A : Γ.X → Array Bool}
    (hn : P Γ n) (ha : P Γ A) (hi : P Γ i) (hj : P Γ j) :
    P Γ (fun x => (graph (n x) (A x)).adj (i x) (j x)) := by
  have lo := (hi.le hj).cond hi hj
  have up := (hi.le hj).cond hj hi
  have atKey := ha.getAddr up lo hn (Real.bool Γ false)
  have ok := (hi.lt hn).and ((hj.lt hn).and (hi.beq hj).not)
  refine (ok.cond atKey (Real.bool Γ false)).eq ?_
  intro x
  simp [graph, Nat.min_def, Nat.max_def, Nat.add_comm]

theorem graph_adj {A : Γ.X → Array Bool} (hn : P Γ Γ.n) (ha : P Γ A) :
    Adj Γ (fun x => graph (Γ.n x) (A x)) :=
  fun _ p _ _ hi hj => reader (hn.lift p) (ha.lift p) hi hj

theorem Adj.relabel {W : Γ.X → List Nat} (h : Adj Γ G) (hw : P Γ W) :
    Adj Γ (fun x => (G x).relabel (W x)) := by
  intro Δ p i j hi hj
  have a := (hw.lift p).atD hi (Real.num Δ 0)
  have b := (hw.lift p).atD hj (Real.num Δ 0)
  exact (h Δ p _ _ a b).eq (fun _ => (Bounded.relabel_adj _ _ _ _).symm)

private theorem degree_p {V : Γ.X → List Nat} (h : Adj Γ G) (hv : P Γ v)
    (hs : P Γ V) (sz : Small Γ (fun x => (V x).length)) :
    P Γ (fun x => (G x).degree (V x) (v x)) := by
  have f := Real.filter hs sz (fun x u => (G x).adj (v x) u)
    (fun Δ p u hu _ => h Δ p _ u (hv.lift p) hu)
  exact f.length

theorem reduce_p (hn : P Γ Γ.n) (hk : P Γ k) (h : Adj Γ G) :
    P Γ (fun x => (reduce (G x) (Γ.n x) (k x)).val) := by
  simp only [reduce_fold]
  have base := hn.range (Small.n Γ)
  have sz : Small Γ (fun x => (List.range (Γ.n x)).length) :=
    (Small.n Γ).mono (fun _ => Nat.le_of_eq List.length_range)
  let step := fun x (_ : Nat) (W : List Nat) =>
    W.filter (fun u => decide (Γ.n x - k x ≤ (G x).degree W u))
  refine base.foldrInv sz base (fun x W => W.length ≤ Γ.n x)
    (fun _ => Nat.le_of_eq List.length_range) step ?_ ?_
  · exact fun _ _ _ _ len => Nat.le_trans (List.length_filter_le _ _) len
  intro Δ p _ V _ hV _ len
  have s : Small Δ (fun y => (V y).length) := ((Small.n Γ).lift p).mono len
  refine Real.filter hV s
    (fun y u => decide (Γ.n (p.get y) - k (p.get y) ≤ (G (p.get y)).degree (V y) u)) ?_
  intro Θ q u hu _
  exact (((hn.sub hk).lift p).lift q).le
    (degree_p ((h.lift p).lift q) hu (hV.lift q) (s.lift q))

private theorem adj_compl {i j : Γ.X → Nat} (h : Adj Γ G) (hi : P Γ i) (hj : P Γ j) :
    P Γ (fun x => (G x).complement.adj (i x) (j x)) := by
  have hg := h Γ (Ext.refl Γ) i j hi hj
  exact (hi.beq hj).not.and hg.not

private theorem earlier (h : Adj Γ G) (hv : P Γ v) (small : Small Γ v) :
    P Γ (fun x => (G x).earlierNeighbors (v x)) := by
  have sz : Small Γ (fun x => (List.range (v x)).length) :=
    small.mono fun _ => Nat.le_of_eq List.length_range
  exact Real.filter (hv.range small) sz (fun x => (G x).complement.adj (v x))
    (fun _ p _ hi _ => adj_compl (h.lift p) (hv.lift p) hi)

private theorem early_bound (G : Graph) (v : Nat) :
    (G.earlierNeighbors v).length ≤ v :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem slot_points (h : Adj Γ G) (hv : P Γ v) (hN : P Γ N) (ht : P Γ t)
    (le : ∀ x, N x ≤ Γ.n x) (iv : ∀ x, v x < N x) (it : ∀ x, t x ≤ N x)
    (deg : ∀ x, (G x).complement.degree (List.range (N x)) (v x) < t x) :
    P Γ (fun x => (makeSlots (G x) (iv x) (it x) (deg x)).points) := by
  have sN : Small Γ N := (Small.n Γ).mono le
  have sv : Small Γ v := sN.mono (fun x => Nat.le_of_lt (iv x))
  have sd : Small Γ (fun x => N x - v x) := sN.mono (fun _ => Nat.sub_le _ _)
  have sz : Small Γ (fun x => (List.range (v x)).length) :=
    sv.mono (fun _ => Nat.le_of_eq List.length_range)
  have sr : Small Γ (fun x => (List.range (N x - v x)).length) :=
    sd.mono (fun _ => Nat.le_of_eq List.length_range)
  have u := earlier h hv sv
  have a := Real.filter (hv.range sv) sz (fun x j => !(G x).complement.adj (v x) j)
    (fun _ p _ hi _ => (adj_compl (h.lift p) (hv.lift p) hi).not)
  have b : P Γ (fun x => (List.range (N x-v x)).map (fun j => v x+j)) :=
    Real.map ((hN.sub hv).range sd) sr (fun x j => v x+j)
      (fun _ p _ hi mem => (hv.lift p).add hi
        ((sv.lift p).add ((sd.lift p).mono (fun y => Nat.le_of_lt (List.mem_range.mp (mem y))))))
  have rest := a.append b (sz.mono (fun _ => List.length_filter_le _ _))
    (sr.mono (fun _ => Nat.le_of_eq (List.length_map _)))
  have points := u.append rest (sv.mono (fun _ => early_bound _ _))
    ((sz.add sr).mono (fun _ => by
      rw [List.length_append, List.length_map]
      exact Nat.add_le_add_right (List.length_filter_le _ _) _))
  simp only [slots_points]
  refine ht.take points ((sv.add (sz.add sr)).mono ?_)
  intro x
  rw [List.length_append, List.length_append, List.length_map]
  exact Nat.add_le_add (early_bound _ _) (Nat.add_le_add_right (List.length_filter_le _ _) _)

theorem slot_active (h : Adj Γ G) (hv : P Γ v) (_hN : P Γ N) (_ht : P Γ t)
    (le : ∀ x, N x ≤ Γ.n x) (iv : ∀ x, v x < N x) (it : ∀ x, t x ≤ N x)
    (deg : ∀ x, (G x).complement.degree (List.range (N x)) (v x) < t x) :
    P Γ (fun x => (makeSlots (G x) (iv x) (it x) (deg x)).active) := by
  have sv : Small Γ v :=
    (Small.n Γ).mono (fun x => Nat.le_trans (Nat.le_of_lt (iv x)) (le x))
  exact (earlier h hv sv).length.range (sv.mono (fun _ => early_bound _ _))

private theorem contained_size {l r : List Nat} (nd : l.Nodup) (sub : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have hi : i ∈ r := sub List.mem_cons_self
    have ss : l ⊆ r.erase i := by
      intro j hj
      have ne : j ≠ i := by
        intro e
        exact (List.nodup_cons.mp nd).1 (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))
    have h := ih (List.nodup_cons.mp nd).2 ss
    rw [List.length_erase_of_mem hi] at h
    have pos := List.length_pos_of_mem hi
    rw [List.length_cons]
    omega

private theorem active_size {g : Graph} {v N t : Nat} (J : Slots g v N t) :
    J.active.length ≤ t := by
  have h : J.active ⊆ List.range t := fun _ h => List.mem_range.mpr (J.small _ h)
  exact Nat.le_trans (contained_size J.distinct h) (Nat.le_of_eq List.length_range)

private theorem direct_p {q z u : Γ.X → Nat} {xs : Γ.X → Vec}
    (hq : P Γ q) (hz : P Γ z) (hN : P Γ N) (hx : P Γ xs) (hv : P Γ v) (hu : P Γ u)
    (sv : Small Γ v) (su : Small Γ u) :
    P Γ (fun x => (directTag (q x) (z x) (N x) (xs x) (v x) (u x)).val) := by
  have sq := sv.mul sv
  have tri : Small Γ (fun x => (v x*v x-v x)/2) :=
    sq.mono (fun _ => Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
  have key := (((hv.mul hv sq).sub hv).div (Real.num Γ 2)).add hu (tri.add su)
  have ok := (hu.lt hv).and ((hv.lt hN).and (key.lt hx.size))
  have val := (hx.get key (Real.num Γ 0)).mod hq
  refine (ok.cond val hz).eq ?_
  intro x
  rw [directTag_val]
  simp

private theorem valid_p {p : Γ.X → List Nat} (h : Adj Γ G)
    (J : ∀ x, Slots (G x) (v x) (N x) (t x))
    (hv : P Γ v) (st : Small Γ t) (hp : P Γ (fun x => (J x).points))
    (ha : P Γ (fun x => (J x).active)) (l : P Γ p) (s : Small Γ (fun x => (p x).length)) :
    P Γ (fun x => validCell (J x) (p x)) := by
  have sa : Small Γ (fun x => (J x).active.length) := st.mono (fun x => active_size (J x))
  have f := Real.all l s (fun x i => (J x).active.contains i) (by
    intro Δ q i hi _
    exact (hi.mem (ha.lift q) (sa.lift q)).eq (fun _ => (List.contains_eq_mem _ _).symm))
  have leaves : P Γ (fun x => (p x).map (slotLeaf (J x))) :=
    Real.map l s (fun x => slotLeaf (J x))
      (fun Δ q _ hi _ => (hp.lift q).atD hi (Real.num Δ 0))
  let block := fun x => v x :: (p x).map (slotLeaf (J x))
  have hb : P Γ block := hv.cons leaves (s.mono (fun _ => Nat.le_of_eq (List.length_map _)))
  have sb : Small Γ (fun x => (block x).length) :=
    s.succ.mono (fun _ => by simp [block])
  refine f.and (Real.all hb sb (fun x i =>
    (block x).all fun j => !(G x).adj i j) ?_)
  intro Δ q i hi _
  refine Real.all (hb.lift q) (sb.lift q) (fun y j => !(G (q.get y)).adj (i y) j) ?_
  intro Θ r j hj _
  exact ((h.lift q) Θ r _ j (hi.lift r) hj).not

private theorem tags_p {p : Γ.X → List Nat} {xs : Γ.X → Vec} {W : Γ.X → CodeField}
    (hv : P Γ v) (hN : P Γ N) (hw : P Γ W) (hx : P Γ xs)
    (sv : Small Γ v) (sn : Small Γ N)
    (J : ∀ x, Slots (G x) (v x) (N x) (t x)) (hp : P Γ (fun x => (J x).points))
    (l : P Γ p) (s : Small Γ (fun x => (p x).length)) :
    P Γ (fun x => (tagProd (direct (W x)).tab (W x).zero (W x).one (J x) (xs x) (p x)).val) := by
  simp only [tagProd_fold]
  refine Real.foldr l s hw.one (fun x i b =>
    alu (direct (W x)).tab true
      (directTag (W x).tab.q (W x).zero (N x) (xs x) (v x) (slotLeaf (J x) i)).val b) ?_
  intro Δ q i b hi hb _
  have hu : P Δ (fun y => slotLeaf (J (q.get y)) (i y)) :=
    (hp.lift q).atD hi (Real.num Δ 0)
  have su : Small Δ (fun y => slotLeaf (J (q.get y)) (i y)) := by
    refine (sn.lift q).mono fun y => ?_
    unfold slotLeaf
    cases h : (J (q.get y)).points[i y]? with
    | none => exact Nat.zero_le _
    | some a => exact Nat.le_of_lt ((J _).bound _ (List.mem_of_getElem? h))
  have a := direct_p (hw.order.lift q) (hw.zero.lift q) (hN.lift q) (hx.lift q) (hv.lift q)
    hu (sv.lift q) su
  exact (hw.lift q).alu (Real.bool Δ true) a hb

theorem init_d {xs : Γ.X → Vec} {W : Γ.X → CodeField}
    (h : Adj Γ G) (hv : P Γ v) (hN : P Γ N) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (hw : P Γ W) (hx : P Γ xs)
    (hn : ∀ x, N x ≤ Γ.n x) (iv : ∀ x, v x < N x)
    (J : ∀ x, Slots (G x) (v x) (N x) (t x))
    (hp : P Γ (fun x => (J x).points)) (ha : P Γ (fun x => (J x).active)) :
    D Γ (fun x => (Uniform.init (direct (W x)).tab (W x).zero (W x).one (J x) (xs x)).val) := by
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  refine Real.tab ht hk (fun x =>
    initCell (direct (W x)).tab (W x).zero (W x).one (J x) (xs x)) ?_
  intro Δ q s hs sm
  have sz : Small Δ (fun y => (s y).length) :=
    (st.lift q).mono (fun y => mask_le (sm y))
  have pos : P Δ (fun y => positions (t (q.get y)) (s y)) :=
    Real.map hs sz (fun y i => t (q.get y)-1-i)
      (fun Θ r _ hi _ => ((((ht.lift q).lift r).sub (Real.num Θ 1)).sub hi))
  have sp : Small Δ (fun y => (positions (t (q.get y)) (s y)).length) :=
    sz.mono (fun _ => Nat.le_of_eq (List.length_map _))
  have good := valid_p (h.lift q) (fun y => J (q.get y)) (hv.lift q) (st.lift q)
    (hp.lift q) (ha.lift q) pos sp
  have sn := (Small.n Γ).mono hn
  have sv := sn.mono (fun x => Nat.le_of_lt (iv x))
  have val := tags_p (hv.lift q) (hN.lift q) (hw.lift q) (hx.lift q) (sv.lift q) (sn.lift q)
    (fun y => J (q.get y)) (hp.lift q) pos sp
  exact (good.cond val (hw.zero.lift q)).eq (fun _ => (initCell_val _ _ _ _ _ _).symm)

end DualColoring.Uniform.Bounded
