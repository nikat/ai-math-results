import DualColoring.DirectGraph

/-!
# Many complement edges force a greedy matching

The first edge and every other edge it deletes are charged to its two
endpoints. The chosen edge is counted just once.
-/
namespace DualColoring.Direct
open Sieve Circuit

def incident (x : Nat) (e : Edge) : Bool := x == e.1 || x == e.2

def other (x : Nat) (e : Edge) := if x = e.1 then e.2 else e.1

theorem other_spec {G : Graph} {n x : Nat} {e : Edge} (h : e ∈ edges G n)
    (a : incident x e) :
    other x e ∈ (List.range n).filter (G.complement.adj x) ∧
      e = (max x (other x e),min x (other x e)) := by
  obtain ⟨lt,hi,edge⟩ := mem_edges.mp h
  simp only [incident,Bool.or_eq_true,beq_iff_eq] at a
  rw [other,List.mem_filter,List.mem_range]
  rcases a with eq|eq
  · subst x
    rw [ite_eq_left rfl]
    exact ⟨⟨by omega,edge⟩,Prod.ext (by simp; omega) (by simp; omega)⟩
  · subst x
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    exact ⟨⟨hi,(G.complement.symm _ _).trans edge⟩,Prod.ext (by simp; omega) (by simp; omega)⟩

theorem incident_bound {G : Graph} {n : Nat} {es : List Edge} (x : Nat)
    (nd : es.Nodup) (sub : es ⊆ edges G n) :
    (es.filter (incident x)).length ≤ G.complement.degree (List.range n) x := by
  have d : ((es.filter (incident x)).map (other x)).Nodup := by
    apply List.pairwise_map.mpr
    apply (nd.sublist List.filter_sublist).imp_of_mem
    intro e f he hf ne eq
    obtain ⟨he,a⟩ := List.mem_filter.mp he
    obtain ⟨hf,b⟩ := List.mem_filter.mp hf
    exact ne (((other_spec (sub he) a).2.trans (by rw [eq])).trans (other_spec (sub hf) b).2.symm)
  rw [← List.length_map (f := other x)]
  apply d.length_le_of_subset
  intro y hy
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp hy
  obtain ⟨he,a⟩ := List.mem_filter.mp h
  exact (other_spec (sub he) a).1

def after (e : Edge) (es : List Edge) :=
  (es.filter (fun x => !incident e.1 x)).filter (fun x => !incident e.2 x)

theorem after_sub (e : Edge) (es : List Edge) :
    (after e es).Sublist es :=
  List.filter_sublist.trans List.filter_sublist

theorem after_bound {G : Graph} {n t : Nat} {e : Edge} {es : List Edge}
    (deg : ∀ v, v<n → G.complement.degree (List.range n) v < t)
    (nd : (e::es).Nodup) (sub : (e::es) ⊆ edges G n) :
    (e::es).length ≤ (after e es).length + (2*t-3) := by
  obtain ⟨earlier,hi,_⟩ := mem_edges.mp (sub (List.mem_cons_self ..))
  have a := Nat.lt_of_le_of_lt (incident_bound e.1 nd sub) (deg _ hi)
  have b := Nat.lt_of_le_of_lt (incident_bound e.2 nd sub) (deg _ (Nat.lt_trans earlier hi))
  rw [List.filter_cons_of_pos (by simp [incident]),List.length_cons] at a b
  let rest := es.filter fun x => !incident e.1 x
  have eq1 := (List.filter_append_perm (incident e.1) es).length_eq
  have eq2 := (List.filter_append_perm (incident e.2) rest).length_eq
  have le := (List.Sublist.filter (incident e.2)
    (show rest.Sublist es from List.filter_sublist)).length_le
  rw [List.length_append] at eq1 eq2
  rw [List.length_cons]
  change (es.filter (incident e.1)).length + rest.length = es.length at eq1
  change (rest.filter (incident e.2)).length + (after e es).length = rest.length at eq2
  omega

def greedy : Nat → List Edge → Blocks
  | 0, _ => []
  | _+1, [] => []
  | k+1, e::es => [e.1,e.2] :: greedy k (after e es)

theorem greedy_mem {k : Nat} {es : List Edge} {x : Nat}
    (hx : x ∈ (greedy k es).flatten) : ∃ f ∈ es, incident x f := by
  induction k generalizing es with
  | zero => simp [greedy] at hx
  | succ k ih =>
    cases es with
    | nil => simp [greedy] at hx
    | cons e es =>
      rw [greedy,List.flatten_cons,List.mem_append] at hx
      rcases hx with h|h
      · exact ⟨e,List.mem_cons_self,by simpa [incident] using h⟩
      obtain ⟨f,hf,h⟩ := ih h
      exact ⟨f,List.mem_cons_of_mem _ ((after_sub e es).subset hf),h⟩

theorem greedy_correct {G : Graph} {n t : Nat}
    (deg : ∀ v, v<n → G.complement.degree (List.range n) v < t)
    (k : Nat) (es : List Edge) (nd : es.Nodup) (sub : es ⊆ edges G n)
    (many : k=0 ∨ (k-1)*(2*t-3) < es.length) :
    let p := greedy k es
    p.flatten.Nodup ∧ p.flatten ⊆ List.range n ∧ (∀ b ∈ p, G.Block b) ∧
      Graph.gain p = k := by
  induction k generalizing es with
  | zero => exact ⟨.nil,List.nil_subset _,by simp [greedy],rfl⟩
  | succ k ih =>
    cases es with
    | nil => simp at many
    | cons e es =>
      have many' : (k=0 ∨ (k-1)*(2*t-3) < (after e es).length) := by
        by_cases zero : k=0
        · exact .inl zero
        have le := after_bound deg nd sub
        have lt := many.resolve_left (Nat.succ_ne_zero _)
        rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (show 1 ≤ k by omega),Nat.succ_mul] at lt
        exact .inr (by omega)
      have h := (after_sub e es).trans ((List.Sublist.refl _).cons e)
      obtain ⟨d,s,b,g⟩ := ih _ (nd.sublist h) (fun _ x => sub (h.subset x)) many'
      obtain ⟨lt,hi,edge⟩ := mem_edges.mp (sub (List.mem_cons_self ..))
      let p := greedy k (after e es)
      have fresh (x : Nat) (hx : x ∈ p.flatten) : e.1 ≠ x ∧ e.2 ≠ x := by
        obtain ⟨f,hf,a⟩ := greedy_mem hx
        obtain ⟨hf,h2⟩ := List.mem_filter.mp hf
        obtain ⟨_,h1⟩ := List.mem_filter.mp hf
        exact ⟨fun eq => by rw [eq,a] at h1; contradiction,
          fun eq => by rw [eq,a] at h2; contradiction⟩
      have blk : G.Block [e.1,e.2] := by
        have no : G.adj e.1 e.2 = false := by simpa [Graph.complement,Nat.ne_of_gt lt] using edge
        simp [Graph.Block,G.loopless,no,G.symm e.2 e.1]
      rw [greedy]
      dsimp only
      refine ⟨?_,?_,?_,?_⟩
      · rw [List.flatten_cons]
        apply List.nodup_append.mpr
        refine ⟨by simp [Nat.ne_of_gt lt],d,?_⟩
        intro x hx y hy eq
        subst x
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        exact hx.elim (Ne.symm (fresh y hy).1) (Ne.symm (fresh y hy).2)
      · rw [List.flatten_cons]
        intro x hx
        rcases List.mem_append.mp hx with h|h
        · simp at h; rw [List.mem_range]; omega
        exact s h
      · intro q hq
        exact (List.mem_cons.mp hq).elim (fun e => e.symm ▸ blk) (b _)
      · simp only [Graph.gain,List.map_cons,List.sum_cons,List.length_cons,List.length_nil] at g ⊢
        rw [g]; omega

theorem greedy_goal {G : Graph} {n t : Nat}
    (deg : ∀ v, v<n → G.complement.degree (List.range n) v < t)
    (many : limit t < (edges G n).length) :
    Goal G n t (complete n (greedy t (edges G n))) := by
  obtain ⟨d,s,b,g⟩ := greedy_correct deg t _ (edges_nd G n) (List.Subset.refl _) (.inr many)
  exact complete_goal d s b g

end DualColoring.Direct
