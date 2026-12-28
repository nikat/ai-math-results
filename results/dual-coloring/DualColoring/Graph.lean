import Std

/-!
Graph reductions for Dual Coloring. Vertices are natural numbers in a finite
list without repetition. The input graph is restricted to the listed vertices.
All degree tests use the original graph and keep the color limit fixed.
-/

namespace DualColoring

structure Graph where
  adj : Nat → Nat → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

namespace Graph

variable (G : Graph) {V W : List Nat} {r v k : Nat}

/-- Colors are bounded only on the listed vertices, allowing an empty palette
on the empty graph. -/
def Colorable (V : List Nat) (r : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ x ∈ V, c x < r) ∧
    ∀ x ∈ V, ∀ y ∈ V, G.adj x y = true → c x ≠ c y

def degree (V : List Nat) (v : Nat) : Nat :=
  (V.filter (G.adj v)).length

def complement (G : Graph) : Graph where
  adj u v := u != v && !G.adj u v
  symm u v := by simp [G.symm u v, bne_comm]
  loopless v := by simp

theorem colorable_iff_fin :
    G.Colorable V r ↔
      ∃ c : {x : Nat // x ∈ V} → Fin r, ∀ x y,
        G.adj x.val y.val = true → c x ≠ c y := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun x => ⟨c x.val, hc _ x.property⟩, ?_⟩
    intro x y edge eq
    exact hp x.val x.property y.val y.property edge (congrArg Fin.val eq)
  · rintro ⟨c, hp⟩
    let f := fun x => if h : x ∈ V then (c ⟨x, h⟩).val else 0
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      simpa only [f, dif_pos hx] using (c ⟨x, hx⟩).isLt
    · intro x hx y hy edge eq
      simp only [f, dif_pos hx, dif_pos hy] at eq
      exact hp ⟨x, hx⟩ ⟨y, hy⟩ edge (Fin.ext eq)

theorem colorable_mono (h : G.Colorable V r) (sub : W ⊆ V) :
    G.Colorable W r := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun x hx => hc x (sub hx),
    fun x hx y hy => hp x (sub hx) y (sub hy)⟩

private theorem length_le_of_nodup_subset (nd : V.Nodup) (sub : V ⊆ W) :
    V.length ≤ W.length := by
  induction V generalizing W with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp nd
    have hW : a ∈ W := sub (by simp)
    have hsub : l ⊆ W.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => ha (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons.mpr (.inr hx)))
    have hh := ih hl hsub
    have he := (List.perm_cons_erase hW).length_eq
    simp only [List.length_cons] at he ⊢
    omega

private theorem unused_color (l : List Nat) (lt : l.length < r) :
    ∃ i, i < r ∧ i ∉ l := by
  apply Classical.byContradiction
  intro h
  have sub : List.range r ⊆ l := by
    intro i hi
    exact Classical.byContradiction (fun hn => h ⟨i, List.mem_range.mp hi, hn⟩)
  have le := length_le_of_nodup_subset List.nodup_range sub
  simp only [List.length_range] at le
  omega

/-- The extension chooses one color unused among the remaining neighbors. -/
private theorem add_vertex (outside : v ∉ W) (deg : G.degree W v < r)
    (h : G.Colorable W r) : G.Colorable (v :: W) r := by
  obtain ⟨c, hc, hp⟩ := h
  obtain ⟨i, hi, fresh⟩ := unused_color ((W.filter (G.adj v)).map c)
    (r := r) (by simpa [degree] using deg)
  have good : ∀ y ∈ W, G.adj v y = true → i ≠ c y := by
    intro y hy vy eq
    exact fresh (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, vy⟩, eq.symm⟩)
  let f := fun x => if x = v then i else c x
  have old (x) (hx : x ∈ W) : f x = c x :=
    if_neg (fun (eq : x = v) => outside (eq ▸ hx))
  have new : f v = i := if_pos rfl
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact new.symm ▸ hi
    · rw [old x hx]
      exact hc x hx
  · intro x hx y hy e
    rcases List.mem_cons.mp hx with ex | hxx
    · subst x
      rcases List.mem_cons.mp hy with ey | hyy
      · subst y
        simp [G.loopless] at e
      · rw [new, old y hyy]
        exact good y hyy e
    · rcases List.mem_cons.mp hy with ey | hyy
      · subst y
        rw [old x hxx, new]
        exact (good x hxx (by rw [G.symm]; exact e)).symm
      · rw [old x hxx, old y hyy]
        exact hp x hxx y hyy e

/-- Deleting a vertex of degree strictly below the color limit preserves
the decision in both directions. -/
theorem delete_iff (nd : V.Nodup) (mem : v ∈ V) (deg : G.degree V v < r) :
    G.Colorable V r ↔ G.Colorable (V.erase v) r := by
  have p := List.perm_cons_erase mem
  constructor
  · intro h
    exact G.colorable_mono h (fun _ hx => List.mem_of_mem_erase hx)
  · intro h
    have outside := (List.nodup_cons.mp (p.nodup nd)).1
    have le : G.degree (V.erase v) v < r := by
      have hp := (p.filter (G.adj v)).length_eq
      simp only [List.filter_cons, G.loopless, Bool.false_eq_true, ↓reduceIte] at hp
      unfold degree at deg ⊢
      omega
    exact G.colorable_mono (G.add_vertex outside le h) p.subset

theorem degree_sum (nd : V.Nodup) (mem : v ∈ V) :
    G.degree V v + G.complement.degree V v + 1 = V.length := by
  have p := List.perm_cons_erase mem
  have outside := (List.nodup_cons.mp (p.nodup nd)).1
  have a := (p.filter (G.adj v)).length_eq
  have b := (p.filter (G.complement.adj v)).length_eq
  simp only [List.filter_cons, Graph.loopless, Bool.false_eq_true, ↓reduceIte] at a b
  have hf : (V.erase v).filter (G.complement.adj v) =
      (V.erase v).filter (fun x => !G.adj v x) := by
    apply List.filter_congr
    intro x hx
    have ne : v ≠ x := fun e => outside (e.symm ▸ hx)
    simp [complement, ne]
  rw [hf] at b
  have h := (List.filter_append_perm (G.adj v) (V.erase v)).length_eq
  rw [List.length_append] at h
  have pl := p.length_eq
  rw [List.length_cons] at pl
  unfold degree
  omega

theorem complement_degree_lt (nd : V.Nodup) (mem : v ∈ V)
    (stable : r ≤ G.degree V v) :
    G.complement.degree V v < V.length - r := by
  have := G.degree_sum nd mem
  omega


/-- Iterating deletion with a fixed palette leaves a trivial positive
instance, or a graph with complement degree below its remaining target. -/
theorem peel_spec {V : List Nat} (nd : V.Nodup) (r : Nat) :
    ∃ W : List Nat, W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      (G.Colorable V r ↔ G.Colorable W r) ∧
      (∀ x ∈ W, G.complement.degree W x < W.length - r) := by
  by_cases h : ∃ x ∈ V, G.degree V x < r
  · obtain ⟨x, hx, hd⟩ := h
    have p := List.perm_cons_erase hx
    have lt : (V.erase x).length < V.length := by
      have eq := p.length_eq
      rw [List.length_cons] at eq
      omega
    obtain ⟨W, hw, nw, le, iff', deg⟩ :=
      peel_spec (List.nodup_cons.mp (p.nodup nd)).2 r
    exact ⟨W, fun _ ha => List.mem_of_mem_erase (hw ha), nw, by omega,
      (G.delete_iff nd hx hd).trans iff', deg⟩
  · refine ⟨V, fun _ hx => hx, nd, Nat.le_refl _, Iff.rfl, ?_⟩
    intro x hx
    exact G.complement_degree_lt nd hx (Nat.le_of_not_lt (fun hn => h ⟨x, hx, hn⟩))
termination_by V.length

/-- A proper color class is precisely a clique of the complement. -/
def Block (B : List Nat) : Prop :=
  B ≠ [] ∧ ∀ x ∈ B, ∀ y ∈ B, G.adj x y = false

theorem block_iff (B : List Nat) :
    G.Block B ↔ B ≠ [] ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.complement.adj x y = true := by
  constructor
  · rintro ⟨ne, hp⟩
    exact ⟨ne, fun x hx y hy h => by simp [complement, h, hp x hx y hy]⟩
  · rintro ⟨ne, hp⟩
    refine ⟨ne, ?_⟩
    intro x hx y hy
    by_cases eq : x = y
    · subst x
      exact G.loopless y
    · have := hp x hx y hy eq
      simpa [complement, eq] using this

/-- On a list of distinct vertices, permutation of the concatenation
enforces full coverage, uniqueness and disjointness of the parts. -/
def Partition (V : List Nat) (P : List (List Nat)) : Prop :=
  P.flatten.Perm V ∧ ∀ B ∈ P, G.Block B

def gain (P : List (List Nat)) : Nat :=
  (P.map (fun B => B.length - 1)).sum

variable {P : List (List Nat)}

theorem gain_add_parts (hp : G.Partition V P) :
    gain P + P.length = V.length := by
  obtain ⟨perm, blocks⟩ := hp
  rw [← perm.length_eq]
  clear perm
  induction P with
  | nil => rfl
  | cons B P ih =>
    have pos := List.length_pos_iff.mpr (blocks B (by simp)).1
    have hh := ih (fun C hc => blocks C (List.mem_cons.mpr (.inr hc)))
    simp only [gain, List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.length_append] at hh ⊢
    omega

private theorem partition_of_coloring (h : G.Colorable V r) :
    ∃ P, G.Partition V P ∧ P.length ≤ r := by
  induction r generalizing V with
  | zero =>
    obtain ⟨c, hc, _⟩ := h
    have empty : V = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro x hx
      have := hc x hx
      omega)
    subst V
    exact ⟨[], ⟨List.Perm.refl _, by simp⟩, by simp⟩
  | succ r ih =>
    obtain ⟨c, hc, hp⟩ := h
    let p := fun x => c x == r
    let B := V.filter p
    let W := V.filter (fun x => !p x)
    have hw : G.Colorable W r := by
      refine ⟨c, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx, ne⟩ := List.mem_filter.mp hx
        have := hc x hx
        simp [p] at ne
        omega
      · intro x hx y hy
        exact hp x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
    obtain ⟨Q, ⟨pq, bq⟩, le⟩ := ih hw
    have perm : (B ++ Q.flatten).Perm V :=
      (pq.append_left B).trans (List.filter_append_perm p V)
    by_cases empty : B = []
    · rw [empty, List.nil_append] at perm
      exact ⟨Q, ⟨perm, bq⟩, by omega⟩
    · refine ⟨B :: Q, ⟨by simpa only [List.flatten_cons] using perm, ?_⟩, by simpa⟩
      intro C hC
      rcases List.mem_cons.mp hC with hCB | hCQ
      · subst C
        refine ⟨empty, ?_⟩
        intro x hx y hy
        obtain ⟨hx, ex⟩ := List.mem_filter.mp hx
        obtain ⟨hy, ey⟩ := List.mem_filter.mp hy
        simp [p] at ex ey
        cases hxy : G.adj x y with
        | false => rfl
        | true => exact False.elim (hp x hx y hy hxy (ex.trans ey.symm))
      · exact bq C hCQ


private theorem coloring_of_partition (h : G.Partition V P) :
    G.Colorable V P.length := by
  obtain ⟨perm, blocks⟩ := h
  apply G.colorable_mono (V := P.flatten) _ perm.symm.subset
  clear perm
  induction P with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons B P ih =>
    have noedge := (blocks B (by simp)).2
    obtain ⟨c, hc, hp⟩ := ih (fun C hC => blocks C (List.mem_cons.mpr (.inr hC)))
    let f := fun x => if x ∈ B then P.length else c x
    have remaining (x) (hx : x ∈ B ++ P.flatten) (hn : x ∉ B) : x ∈ P.flatten :=
      (List.mem_append.mp hx).resolve_left hn
    rw [List.flatten_cons, List.length_cons]
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      by_cases h : x ∈ B
      · simp [f, h]
      · simpa [f, h] using Nat.lt_succ_of_lt (hc x (remaining x hx h))
    · intro x hx y hy e
      by_cases ax : x ∈ B <;> by_cases ay : y ∈ B
      · rw [noedge x ax y ay] at e
        contradiction
      · simp only [f, if_pos ax, if_neg ay]
        exact (Nat.ne_of_lt (hc y (remaining y hy ay))).symm
      · simp only [f, if_neg ax, if_pos ay]
        exact Nat.ne_of_lt (hc x (remaining x hx ax))
      · simp only [f, if_neg ax, if_neg ay]
        exact hp x (remaining x hx ax) y (remaining y hy ay) e

theorem colorable_iff_partition :
    G.Colorable V r ↔ ∃ P, G.Partition V P ∧ P.length ≤ r := by
  refine ⟨G.partition_of_coloring, ?_⟩
  rintro ⟨P, hp, le⟩
  obtain ⟨c, hc, proper⟩ := G.coloring_of_partition hp
  exact ⟨c, fun x hx => Nat.lt_of_lt_of_le (hc x hx) le, proper⟩

/-- Splitting a nonsingleton part increases the number of parts by one. -/
private theorem split_once (h : G.Partition V P) (lt : P.length < V.length) :
    ∃ Q, G.Partition V Q ∧ Q.length = P.length + 1 := by
  obtain ⟨perm, blocks⟩ := h
  rw [← perm.length_eq] at lt
  suffices ∃ Q : List (List Nat), Q.flatten = P.flatten ∧ (∀ C ∈ Q, G.Block C) ∧
      Q.length = P.length + 1 by
    obtain ⟨Q, eq, bq, len⟩ := this
    exact ⟨Q, ⟨by rw [eq]; exact perm, bq⟩, len⟩
  clear perm
  induction P with
  | nil => simp at lt
  | cons B P ih =>
    have hb := blocks B (by simp)
    have bp (C) (hC : C ∈ P) := blocks C (List.mem_cons.mpr (.inr hC))
    cases B with
    | nil => exact False.elim (hb.1 rfl)
    | cons x xs =>
      by_cases ex : xs = []
      · subst xs
        simp only [List.length_cons, List.flatten_cons, List.length_append,
          List.length_nil] at lt
        obtain ⟨Q, eq, bq, len⟩ := ih (by omega) bp
        exact ⟨[x] :: Q, by simp [eq], by simpa using And.intro hb bq, by simp [len]⟩
      · have single : G.Block [x] := by simp [Block, G.loopless]
        have rest : G.Block xs := by
          refine ⟨ex, fun u hu v hv => ?_⟩
          exact hb.2 u (List.mem_cons.mpr (.inr hu)) v (List.mem_cons.mpr (.inr hv))
        refine ⟨[x] :: xs :: P, by simp, ?_, by simp⟩
        simpa using And.intro single (And.intro rest bp)

theorem refine_partition (h : G.Partition V P) (le : P.length ≤ r) (bound : r ≤ V.length) :
    ∃ Q, G.Partition V Q ∧ Q.length = r := by
  induction r generalizing P with
  | zero => exact ⟨P, h, by omega⟩
  | succ r ih =>
    by_cases eq : P.length = r + 1
    · exact ⟨P, h, eq⟩
    · obtain ⟨Q, hq, qe⟩ := ih h (by omega) (by omega)
      obtain ⟨R, hr, re⟩ := G.split_once hq (by omega)
      exact ⟨R, hr, by omega⟩

/-- Dual Coloring is equivalent to attaining exactly the requested gain. -/
theorem dual_iff_exact_gain (le : k ≤ V.length) :
    G.Colorable V (V.length - k) ↔ ∃ P, G.Partition V P ∧ gain P = k := by
  rw [G.colorable_iff_partition]
  constructor
  · rintro ⟨P, hp, len⟩
    obtain ⟨Q, hq, qe⟩ := G.refine_partition hp len (Nat.sub_le _ _)
    have := G.gain_add_parts hq
    exact ⟨Q, hq, by omega⟩
  · rintro ⟨P, hp, eq⟩
    have := G.gain_add_parts hp
    exact ⟨P, hp, by omega⟩

/-- Combine the reductions. The surviving target is in the original
parameter range, every complementary degree is strictly smaller than that
target, and the surviving instance asks for exact gain. -/
theorem reduction (nd : V.Nodup) (le : k ≤ V.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (∀ x ∈ W, G.complement.degree W x < t) ∧
      (G.Colorable V (V.length - k) ↔ ∃ P, G.Partition W P ∧ gain P = t) := by
  obtain ⟨W, sub, nw, len, col, deg⟩ := G.peel_spec nd (V.length - k)
  refine ⟨W, W.length - (V.length - k), sub, nw, len, rfl, by omega, deg, ?_⟩
  rw [col]
  by_cases h : V.length - k ≤ W.length
  · have eq : W.length - (W.length - (V.length - k)) = V.length - k := by omega
    have hh := G.dual_iff_exact_gain (V := W) (Nat.sub_le W.length (V.length - k))
    rw [eq] at hh
    exact hh
  · have empty : W = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro x hx
      have := deg x hx
      omega)
    subst W
    constructor
    · intro _
      exact ⟨[], ⟨List.Perm.refl _, by simp⟩, by simp [gain]⟩
    · intro _
      exact ⟨fun _ => 0, by simp, by simp⟩

/-- Renumber the listed vertices by positions in the list. Only indices
strictly below the list length are used in the reduction. -/
def relabel (W : List Nat) : Graph where
  adj i j := G.adj W[i]! W[j]!
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

private theorem range_map_vertices (W : List Nat) :
    (List.range W.length).map (fun i : Nat => W[i]!) = W := by
  apply List.ext_getElem (by simp)
  intro i h hi
  rw [List.getElem_map, List.getElem_range]
  exact getElem!_pos W i hi

private theorem representative (W : List Nat) {x : Nat} (hx : x ∈ W) :
    ∃ i, i ∈ List.range W.length ∧ W[i]! = x := by
  apply (List.mem_map (f := fun i : Nat => W[i]!)).mp
  rwa [range_map_vertices]

theorem relabel_colorable :
    (G.relabel W).Colorable (List.range W.length) r ↔ G.Colorable W r := by
  let pos (x : Nat) := if h : x ∈ W then Classical.choose (representative W h) else 0
  have idx (x) (hx : x ∈ W) : pos x ∈ List.range W.length ∧ W[pos x]! = x := by
    simpa only [pos, dif_pos hx] using Classical.choose_spec (representative W hx)
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun x => c (pos x), fun x hx => hc _ (idx x hx).1, ?_⟩
    intro x hx y hy e
    apply hp _ (idx x hx).1 _ (idx y hy).1
    change G.adj W[pos x]! W[pos y]! = true
    rwa [(idx x hx).2, (idx y hy).2]
  · rintro ⟨c, hc, hp⟩
    have atPos (i) (hi : i ∈ List.range W.length) : W[i]! ∈ W := by
      rw [getElem!_pos W i (List.mem_range.mp hi)]
      exact List.getElem_mem _
    exact ⟨fun i => c W[i]!, fun i hi => hc _ (atPos i hi),
      fun i hi j hj => hp _ (atPos i hi) _ (atPos j hj)⟩

theorem relabel_degree (i : Nat) :
    (G.relabel W).degree (List.range W.length) i = G.degree W W[i]! := by
  have eq := congrArg (fun l => (List.filter (G.adj W[i]!) l).length) (range_map_vertices W)
  simp only [List.filter_map, List.length_map] at eq
  exact eq

/-- The output uses exactly the vertex convention of the free-root circuit.
The empty residual graph has target zero. -/
theorem range_reduction (nd : V.Nodup) (le : k ≤ V.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (∀ i, i < W.length →
        (G.relabel W).complement.degree (List.range W.length) i < t) ∧
      (G.Colorable V (V.length - k) ↔
        ∃ P, (G.relabel W).Partition (List.range W.length) P ∧ gain P = t) := by
  obtain ⟨W, t, sub, nw, len, eq, bound, deg, dec⟩ := G.reduction nd le
  refine ⟨W, t, sub, nw, len, eq, bound, ?_, ?_⟩
  · intro i hi
    have hmem : W[i]! ∈ W := by rw [getElem!_pos W i hi]; exact List.getElem_mem _
    have a := G.degree_sum nw hmem
    have b := (G.relabel W).degree_sum List.nodup_range (List.mem_range.mpr hi)
    rw [G.relabel_degree, List.length_range] at b
    have := deg _ hmem
    omega
  · rw [dec, ← G.dual_iff_exact_gain (show t ≤ W.length by omega),
        ← (G.relabel W).dual_iff_exact_gain
          (show t ≤ (List.range W.length).length by rw [List.length_range]; omega),
        G.relabel_colorable, List.length_range]

end Graph
end DualColoring

