import DualColoring.DirectBits
import DualColoring.Decision

/-!
# Residual partitions, relabeling and isolated vertices

All vertices outside the support of the complement edge list can only
occur as singletons. The smaller graph is relabeled by increasing indices.
The ordering has no dependence on a matching or a vertex cover.
-/
namespace DualColoring.Direct
open Sieve Circuit

def Goal (G : Graph) (n t : Nat) (p : Blocks) : Prop :=
  G.Partition (List.range n) p ∧ Graph.gain p = t

def Feasible (G : Graph) (n t : Nat) : Prop := ∃ p, Goal G n t p

theorem feasible_iff {G : Graph} {n t : Nat} :
    Feasible G n t ↔ ∃ p, p ∈ eligible G n t := by
  unfold Feasible Goal
  rw [G.range_parts]
  simp only [mem_eligible]

theorem live_perm (n : Nat) : (liveList n (fun _ => true)).Perm (List.range n) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [(nd_live _ _).count,List.nodup_range.count]
  simp [mem_live]

theorem eligible_goal {G : Graph} {n t : Nat} {p : Blocks}
    (h : p ∈ eligible G n t) : Goal G n t p := by
  obtain ⟨h,g⟩ := mem_eligible.mp h
  obtain ⟨f,b⟩ := G.parts_sound h
  exact ⟨⟨f.trans (live_perm n),b⟩,g⟩

theorem edge_lower {G : Graph} {n t : Nat} (yes : Feasible G n t) :
    t ≤ (edges G n).length := by
  obtain ⟨p,hp⟩ := feasible_iff.mp yes
  obtain ⟨h,g⟩ := mem_eligible.mp hp
  have le := (tags_nodup h).length_le_of_subset (tags_subset h)
  rwa [tags_length,g] at le

theorem perm_of_mem {α : Type} [DecidableEq α] {l r : List α}
    (d : l.Nodup) (e : r.Nodup) (m : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro x
  rw [d.count,e.count]
  by_cases h : x ∈ l
  · simp [h,(m x).mp h]
  · simp [h,show x ∉ r from fun e => h ((m x).mpr e)]

def singles (l : List Nat) : Blocks := l.map fun x => [x]

theorem single_flat (l : List Nat) : (singles l).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [singles,List.map_cons,List.flatten_cons] at ih ⊢; rw [ih]; rfl

theorem gain_append (p q : Blocks) :
    Graph.gain (p++q) = Graph.gain p + Graph.gain q := by
  simp [Graph.gain]

theorem single_gain (l : List Nat) : Graph.gain (singles l) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [singles,Graph.gain] at ih ⊢; exact ih

def complete (n : Nat) (p : Blocks) :=
  p ++ singles ((List.range n).filter fun x => decide (x ∉ p.flatten))

theorem complete_goal {G : Graph} {n t : Nat} {p : Blocks}
    (nd : p.flatten.Nodup) (sub : p.flatten ⊆ List.range n)
    (ok : ∀ b ∈ p, G.Block b) (gain : Graph.gain p = t) :
    Goal G n t (complete n p) := by
  unfold complete
  refine ⟨⟨?_,?_⟩, by rw [gain_append,single_gain,Nat.add_zero,gain]⟩
  · rw [List.flatten_append,single_flat]
    apply perm_of_mem _ List.nodup_range
    · intro x
      simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
      constructor
      · exact fun h => h.elim (fun e => sub e) And.left
      · intro h
        by_cases hx : x ∈ p.flatten
        · exact .inl hx
        · exact .inr ⟨h,hx⟩
    · apply List.nodup_append.mpr
      refine ⟨nd,List.nodup_range.sublist List.filter_sublist,?_⟩
      intro a ha b hb e
      exact (of_decide_eq_true (List.mem_filter.mp hb).2) (e ▸ ha)
  · intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact ok _ h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp [Graph.Block,G.loopless]

def relist (W : List Nat) (p : Blocks) := p.map (List.map (fun i : Nat => W[i]!))

theorem map_vertices (W : List Nat) :
    (List.range W.length).map (fun i : Nat => W[i]!) = W := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,getElem!_pos W i hj]

theorem relist_partition {G : Graph} {W : List Nat} {p : Blocks} {t : Nat}
    (h : Goal (G.relabel W) W.length t p) :
    G.Partition W (relist W p) ∧ Graph.gain (relist W p) = t := by
  obtain ⟨⟨f,b⟩,g⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [relist,← List.map_flatten]
    have e := f.map (fun i : Nat => W[i]!)
    rwa [map_vertices] at e
  · intro q hq
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hq
    refine ⟨by simp [(b _ hB).1],?_⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact (b _ hB).2 i hi j hj
  · simpa [Graph.gain,relist,Function.comp_def] using g

def endpoints (es : List Edge) : List Nat := es.flatMap fun e => [e.1,e.2]

theorem endpoints_length (es : List Edge) : (endpoints es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [endpoints,List.flatMap_cons,List.length_append,
      List.length_cons,List.length_nil] at ih ⊢; omega

def supported (G : Graph) (n x : Nat) : Bool := decide (x ∈ endpoints (edges G n))

def supportFrom (n : Nat) (es : List Edge) :=
  let ys := endpoints es
  (List.range n).filter (fun x => decide (x ∈ ys))

def support (G : Graph) (n : Nat) := supportFrom n (edges G n)

theorem support_sorted (G : Graph) (n : Nat) : (support G n).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist List.filter_sublist

theorem support_nd (G : Graph) (n : Nat) : (support G n).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem support_bound (G : Graph) (n : Nat) :
    (support G n).length ≤ 2 * (edges G n).length := by
  rw [← endpoints_length]
  exact (support_nd G n).length_le_of_subset fun _ h =>
    of_decide_eq_true (List.mem_filter.mp h).2

theorem supported_of_adj {G : Graph} {n x y : Nat} (hx : x < n) (hy : y < n)
    (adj : G.complement.adj x y = true) : supported G n x = true := by
  apply decide_eq_true
  apply List.mem_flatMap.mpr
  by_cases h : y<x
  · exact ⟨(x,y),mem_edges.mpr ⟨h,hx,adj⟩,by simp⟩
  have ne : x≠y := by intro e; subst x; simp [Graph.loopless] at adj
  exact ⟨(y,x),mem_edges.mpr ⟨by change x<y; omega,hy,(G.complement.symm y x).trans adj⟩,by simp⟩


/-- A block of size at least two survives in full. Singleton blocks
may disappear. The projection never loses gain. -/
theorem restrict_gain {G : Graph} {n : Nat} {p : Blocks}
    (sub : p.flatten ⊆ List.range n) (nd : p.flatten.Nodup)
    (ok : ∀ b ∈ p, G.Block b) :
    ∃ r : Blocks, r.flatten = p.flatten.filter (supported G n) ∧
      (∀ b ∈ r, G.Block b) ∧ Graph.gain r = Graph.gain p := by
  induction p with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons b p ih =>
    rw [List.flatten_cons] at sub nd ⊢
    obtain ⟨dis,hd,_⟩ := List.nodup_append.mp nd
    have valid := ok b (List.mem_cons_self ..)
    have inRange (x) (hx : x ∈ b) : x<n :=
      List.mem_range.mp (sub (List.mem_append_left _ hx))
    obtain ⟨r,eq,good,g⟩ := ih (fun _ h => sub (List.mem_append_right _ h)) hd
      (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    rw [List.filter_append, ← eq]
    by_cases all : ∀ x ∈ b, supported G n x = true
    · refine ⟨b::r,by rw [List.filter_eq_self.mpr all]; rfl, ?_,?_⟩
      · exact fun x h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ valid) (good _)
      · simp only [Graph.gain,List.map_cons,List.sum_cons] at g ⊢; rw [g]
    · obtain ⟨x,hx,nx⟩ : ∃ x ∈ b, supported G n x ≠ true := by
        exact Classical.byContradiction fun h => all fun x hx =>
          Classical.byContradiction fun he => h ⟨x,hx,he⟩
      have one : b=[x] := by
        have only (y : Nat) (hy : y ∈ b) : y=x := by
          by_cases e : x=y
          · exact e.symm
          exact False.elim (nx (supported_of_adj (inRange _ hx) (inRange _ hy)
            (((G.block_iff _).mp valid).2 x hx y hy e)))
        cases b with
        | nil => simp at hx
        | cons y ys =>
          have e := only y (List.mem_cons_self ..)
          have empty : ys = [] := List.eq_nil_iff_forall_not_mem.mpr (by
            intro z hz
            have h := only z (List.mem_cons_of_mem _ hz)
            exact (List.nodup_cons.mp dis).1 (e ▸ h ▸ hz))
          rw [e,empty]
      refine ⟨r,by simp [one,nx],good,?_⟩
      simp [Graph.gain,one] at g ⊢
      exact g

theorem restrict_partition {G : Graph} {n t : Nat} (h : Feasible G n t) :
    ∃ p, G.Partition (support G n) p ∧ Graph.gain p = t := by
  obtain ⟨p,⟨f,b⟩,g⟩ := h
  obtain ⟨q,e,v,z⟩ := restrict_gain f.subset (f.symm.nodup List.nodup_range) b
  exact ⟨q,⟨by rw [e]; exact f.filter _,v⟩,z.trans g⟩

theorem support_feasible {G : Graph} {n t : Nat} (h : Feasible G n t) :
    let W := support G n
    t ≤ W.length ∧ Feasible (G.relabel W) W.length t := by
  let W := support G n
  obtain ⟨q,hq,g⟩ := restrict_partition h
  have bound : t ≤ W.length := by
    have hx := G.gain_add_parts hq
    unfold W
    omega
  have col := (G.dual_iff_exact_gain bound).mpr ⟨q,hq,g⟩
  refine ⟨bound,?_⟩
  have b : t ≤ (List.range W.length).length := by rwa [List.length_range]
  unfold Feasible Goal
  rw [← (G.relabel W).dual_iff_exact_gain b,G.relabel_colorable,List.length_range]
  exact col

theorem expand_goal {G : Graph} {n t : Nat} {p : Blocks}
    (h : Goal (G.relabel (support G n)) (support G n).length t p) :
    Goal G n t (complete n (relist (support G n) p)) := by
  obtain ⟨⟨f,b⟩,g⟩ := relist_partition h
  exact complete_goal (f.symm.nodup (support_nd G n))
    (fun _ hx => (List.mem_filter.mp (f.subset hx)).1) b g


def atVertex (W : List Nat) (i : Nat) := W[i]!

theorem at_mem {W : List Nat} {i : Nat} (h : i < W.length) : atVertex W i ∈ W := by
  rw [atVertex,getElem!_pos W i h]
  exact List.getElem_mem _

theorem at_lt {W : List Nat} (nd : W.Pairwise (· < ·)) {i j : Nat}
    (h : i<j) (hj : j<W.length) : atVertex W i < atVertex W j := by
  rw [atVertex,atVertex,getElem!_pos W i (by omega),getElem!_pos W j hj]
  exact List.pairwise_iff_getElem.mp nd _ _ _ _ h

theorem at_inj {W : List Nat} (nd : W.Nodup) {i j : Nat} (hi : i<W.length)
    (hj : j<W.length) (e : atVertex W i = atVertex W j) : i=j := by
  rw [atVertex,atVertex,getElem!_pos W i hi,getElem!_pos W j hj] at e
  by_cases h : i<j
  · exact False.elim (List.pairwise_iff_getElem.mp nd i j hi hj h e)
  by_cases g : j<i
  · exact False.elim (List.pairwise_iff_getElem.mp nd j i hj hi g e.symm)
  omega

theorem at_adj (G : Graph) {W : List Nat} (nd : W.Nodup)
    {i j : Nat} (hi : i<W.length) (hj : j<W.length) :
    (G.relabel W).complement.adj i j =
      G.complement.adj (atVertex W i) (atVertex W j) := by
  by_cases e : i=j
  · subst j; simp [Graph.loopless]
  have ne : atVertex W i ≠ atVertex W j := fun h => e (at_inj nd hi hj h)
  simp only [Graph.complement,bne_iff_ne.mpr e,bne_iff_ne.mpr ne]
  rfl

theorem support_degree {G : Graph} {n t : Nat}
    (deg : ∀ v, v < n → G.complement.degree (List.range n) v < t) :
    let W := support G n
    ∀ i, i<W.length → (G.relabel W).complement.degree (List.range W.length) i < t := by
  intro W i hi
  have lo := List.mem_range.mp (List.mem_filter.mp (at_mem hi)).1
  have h : ((List.range W.length).filter ((G.relabel W).complement.adj i)).map
        (atVertex W) = W.filter (G.complement.adj (atVertex W i)) := by
    have e : (List.range W.length).map (atVertex W) = W := map_vertices W
    conv => rhs; arg 2; rw [← e]
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro j hj
    exact at_adj G (support_nd G n) hi (List.mem_range.mp hj)
  have le := (List.Sublist.filter (G.complement.adj (atVertex W i))
    (show W.Sublist (List.range n) from List.filter_sublist)).length_le
  have len := congrArg List.length h
  rw [List.length_map] at len
  rw [Graph.degree,len]
  exact Nat.lt_of_le_of_lt le (deg _ lo)

def embed (W : List Nat) (e : Edge) : Edge :=
  (atVertex W e.1,atVertex W e.2)

theorem induced_edges (G : Graph) (n : Nat) :
    let W := support G n
    ((edges (G.relabel W) W.length).map (embed W)).Perm (edges G n) := by
  intro W
  have ord : W.Pairwise (· < ·) := support_sorted G n
  have nd : W.Nodup := support_nd G n
  apply perm_of_mem _ (edges_nd _ _)
  · intro e
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      obtain ⟨lt,r,edge⟩ := mem_edges.mp hf
      exact mem_edges.mpr ⟨at_lt ord lt r,List.mem_range.mp (List.mem_filter.mp (at_mem r)).1,
        (at_adj G nd r (Nat.lt_trans lt r)).symm.trans edge⟩
    · intro h
      obtain ⟨lo,hi,adj⟩ := mem_edges.mp h
      have hx : e.1 ∈ W := List.mem_filter.mpr
        ⟨List.mem_range.mpr hi,supported_of_adj hi (Nat.lt_trans lo hi) adj⟩
      have hy : e.2 ∈ W := List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.lt_trans lo hi),
          supported_of_adj (Nat.lt_trans lo hi) hi ((G.complement.symm _ _).trans adj)⟩
      have eW : (List.range W.length).map (atVertex W) = W := map_vertices W
      rw [← eW] at hx hy
      obtain ⟨i,hi',ex⟩ := List.mem_map.mp hx
      obtain ⟨j,hj',ey⟩ := List.mem_map.mp hy
      have ri := List.mem_range.mp hi'
      have rj := List.mem_range.mp hj'
      have early : j<i := by
        by_cases h : i<j
        · have hl := at_lt ord h rj; omega
        by_cases e : i=j
        · subst j; omega
        omega
      refine List.mem_map.mpr ⟨(i,j),mem_edges.mpr ⟨early,ri,?_⟩,Prod.ext ex ey⟩
      change (G.relabel W).complement.adj i j = true
      rw [at_adj G nd ri rj,ex,ey,adj]
  · apply List.pairwise_map.mpr
    apply (edges_nd _ _).imp_of_mem
    intro e f he hf ne eq
    obtain ⟨a,b,_⟩ := mem_edges.mp he
    obtain ⟨c,d,_⟩ := mem_edges.mp hf
    exact ne (Prod.ext (at_inj nd b d (congrArg Prod.fst eq))
      (at_inj nd (Nat.lt_trans a b) (Nat.lt_trans c d) (congrArg Prod.snd eq)))

def compress (G : Graph) (n t : Nat)
    (deg : ∀ v, v < n → G.complement.degree (List.range n) v < t)
    (enough : t ≤ (support G n).length) : Kernel :=
  ⟨G.relabel (support G n),(support G n).length,t,enough,support_degree deg⟩

theorem compress_size (G : Graph) (n t : Nat)
    (deg : ∀ v, v < n → G.complement.degree (List.range n) v < t)
    (enough : t ≤ (support G n).length) :
    M (compress G n t deg enough) = (edges G n).length := by
  have h := (induced_edges G n).length_eq
  rw [List.length_map] at h
  exact h

end DualColoring.Direct
