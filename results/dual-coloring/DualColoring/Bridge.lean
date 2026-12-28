import DualColoring.Partitions
import DualColoring.Choices

/-! Graph interpretation of the summation index of the free-root circuit. -/
namespace DualColoring.Graph
open Circuit
variable (G : Graph)

theorem parts_sound {n : Nat} {s : Live} {P : List (List Nat)}
    (hp : P ∈ parts G.choices n s) : G.Partition (liveList n s) P := by
  induction n generalizing s P with
  | zero =>
    simp [parts] at hp
    subst P
    exact ⟨List.Perm.refl _, by simp⟩
  | succ n ih =>
    rw [parts] at hp
    rw [liveList]
    split at hp <;> rename_i hn
    · rw [if_pos hn]
      obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
      split at hp
      next hs =>
        obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hp
        obtain ⟨nd,lt⟩ := opts_spec G.choices hq
        obtain ⟨perm, blocks⟩ := ih hQ
        have hb : G.Block (n :: q) := by
          rcases List.mem_cons.mp hq with rfl | h
          · simp [Block, G.loopless]
          · exact (G.mem_choices.mp h).2.2.2
        refine ⟨?_, ?_⟩
        · exact ((perm.append_left q).trans (live_split nd lt hs)).cons n
        · simpa using And.intro hb blocks
      next => simp at hp
    · rw [if_neg hn]
      exact ih hp

private theorem remove_prefix {a b c : List Nat} (h : (a ++ b).Perm (a ++ c)) :
    b.Perm c := by
  induction a with
  | nil => exact h
  | cons i a ih => exact ih h.cons_inv

private theorem take_block {n : Nat} {s : Live} {P : List (List Nat)}
    (h : G.Partition (n :: liveList n s) P) :
    ∃ q Q, q ∈ opts G.choices n ∧ q.all s = true ∧
      G.Partition (liveList n (erase s q)) Q ∧ P.length = Q.length + 1 := by
  obtain ⟨perm, blks⟩ := h
  obtain ⟨B,hB,hn⟩ := List.mem_flatten.mp (perm.symm.subset (List.mem_cons_self ..))
  let Q := P.erase B
  let u := B.erase n
  have pp : P.Perm (B :: Q) := List.perm_cons_erase hB
  have bp : B.Perm (n :: u) := List.perm_cons_erase hn
  have rem : (u ++ Q.flatten).Perm (liveList n s) := by
    have h1 : (B ++ Q.flatten).Perm (n :: liveList n s) :=
      pp.flatten.symm.trans perm
    exact ((bp.symm.append_right Q.flatten).trans h1).cons_inv
  have nd := (List.nodup_append.mp (rem.symm.nodup (nd_live n s))).1
  have mem : ∀ i ∈ u, i < n ∧ s i = true :=
    fun i hi => mem_live.mp (rem.subset (List.mem_append_left _ hi))
  have blk : G.Block (n :: u) := by
    refine ⟨by simp, fun i hi j hj => ?_⟩
    exact (blks B hB).2 i (bp.symm.subset hi) j (bp.symm.subset hj)
  obtain ⟨q,hq,ok⟩ := G.choices_complete nd (fun i hi => (mem i hi).1) blk
  have hs := List.all_eq_true.mpr (show ∀ i ∈ q, s i = true from
    fun i hi => (mem i (hq.subset hi)).2)
  have sub := live_split (hq.symm.nodup nd) (fun i hi => (mem i (hq.subset hi)).1) hs
  refine ⟨q, Q, List.mem_cons.mpr ok, hs, ⟨?_, ?_⟩, pp.length_eq⟩
  · exact remove_prefix (((hq.append_right _).trans rem).trans sub.symm)
  · exact fun b hb => blks b (pp.symm.subset (List.mem_cons_of_mem _ hb))


theorem parts_complete {n : Nat} {s : Live} {P : List (List Nat)}
    (hp : G.Partition (liveList n s) P) :
    ∃ Q ∈ parts G.choices n s, Q.length = P.length := by
  induction n generalizing s P with
  | zero =>
    have he := G.gain_add_parts hp
    simp [liveList] at he
    exact ⟨[], by simp [parts], by simp [he]⟩
  | succ n ih =>
    rw [liveList] at hp
    rw [parts]
    split at hp <;> rename_i hn
    · rw [if_pos hn]
      obtain ⟨q,Q,hq,hs,hQ,hp⟩ := G.take_block hp
      obtain ⟨U,hu,he⟩ := ih hQ
      refine ⟨(n :: q) :: U, List.mem_flatMap.mpr ⟨q,hq,?_⟩, by simp [he, hp]⟩
      rw [if_pos hs]
      exact List.mem_map.mpr ⟨U, hu, rfl⟩
    · rw [if_neg hn]
      exact ih hp

theorem range_parts (n t : Nat) :
    (∃ P, G.Partition (List.range n) P ∧ gain P = t) ↔
      ∃ P ∈ parts G.choices n (fun _ => true), gain P = t := by
  have h : (liveList n (fun _ => true)).Perm (List.range n) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [(nd_live _ _).count, List.nodup_range.count]
    simp [mem_live]
  constructor
  · rintro ⟨P,hP,ht⟩
    have hp : G.Partition (liveList n (fun _ => true)) P := ⟨hP.1.trans h.symm, hP.2⟩
    obtain ⟨Q,hq,he⟩ := G.parts_complete hp
    have := G.gain_add_parts hp
    have := G.gain_add_parts (G.parts_sound hq)
    exact ⟨Q,hq,by omega⟩
  · rintro ⟨P,hp,ht⟩
    obtain ⟨perm,blks⟩ := G.parts_sound hp
    exact ⟨P,⟨perm.trans h,blks⟩,ht⟩

/-- For arbitrary original graphs, reduce the decision directly to the
existence of a gain-t summand in the specification of the circuit. -/
theorem circuit_reduction {V : List Nat} {k : Nat} (nd : V.Nodup) (le : k ≤ V.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (∀ i, i < W.length →
        (G.relabel W).complement.degree (List.range W.length) i < t) ∧
      (G.Colorable V (V.length - k) ↔
        ∃ P ∈ parts (G.relabel W).choices W.length (fun _ => true), gain P = t) := by
  obtain ⟨W,t,hw,nw,len,eq,lt,deg,iff'⟩ := G.range_reduction nd le
  exact ⟨W,t,hw,nw,len,eq,lt,deg,iff'.trans ((G.relabel W).range_parts _ _)⟩

end DualColoring.Graph
