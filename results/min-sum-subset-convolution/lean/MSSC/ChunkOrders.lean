import MSSC.Parts

/-!
Choose one order for each chunk. Label the positions before gathering the
first parts of all chunks, followed by all second parts and all third parts.
The orders are built from the prescribed histograms alone. No positions are
lost when a part is empty or when chunk lengths differ.
-/
namespace MSSC.Covering

private def regroup {α : Type} (t r : Triple) (p q : List α) : List α :=
  let u := p.drop t.1.length
  let v := q.drop r.1.length
  (p.take t.1.length ++ q.take r.1.length) ++
    ((u.take t.2.1.length ++ v.take r.2.1.length) ++
     (u.drop t.2.1.length ++ v.drop r.2.1.length))

private theorem gather_perm {α : Type} (a b c d e f : List α) :
    ((a ++ (b ++ c)) ++ (d ++ (e ++ f))).Perm
      ((a ++ d) ++ ((b ++ e) ++ (c ++ f))) := by
  rw [List.append_assoc a, List.append_assoc a]
  apply List.Perm.append_left
  apply (List.perm_append_comm_assoc (b ++ c) d (e ++ f)).trans
  apply List.Perm.append_left
  rw [List.append_assoc b, List.append_assoc b]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

private theorem regroup_perm {α : Type} (t r : Triple) (p q : List α) :
    (p ++ q).Perm (regroup t r p q) := by
  have h := gather_perm (p.take t.1.length)
    ((p.drop t.1.length).take t.2.1.length) ((p.drop t.1.length).drop t.2.1.length)
    (q.take r.1.length) ((q.drop r.1.length).take r.2.1.length)
    ((q.drop r.1.length).drop r.2.1.length)
  rw [List.take_append_drop, List.take_append_drop, List.take_append_drop,
    List.take_append_drop] at h
  exact h

private theorem regroup_map {α δ : Type} (t r : Triple) (p q : List α) (f : α → δ) :
    (regroup t r p q).map f = regroup t r (p.map f) (q.map f) := by
  simp only [regroup, List.map_append, List.map_take, List.map_drop]

private theorem merge_cons (t : Triple) (ts : List Triple) :
    mergeParts (t :: ts) =
      (t.1 ++ (mergeParts ts).1, t.2.1 ++ (mergeParts ts).2.1,
       t.2.2 ++ (mergeParts ts).2.2) := rfl

private theorem arranged_three {t : Triple} {w : List Tint}
    (h : Arranged (tripleShape t) w) :
    ∃ a b c, w = a ++ (b ++ c) ∧ a.Perm t.1 ∧ b.Perm t.2.1 ∧ c.Perm t.2.2 := by
  obtain ⟨a,s,rfl,ha,b,u,rfl,hb,c,v,rfl,hc,hv⟩ := h
  change v = [] at hv
  exact ⟨a,b,c,by rw [hv,List.append_nil],ha,hb,hc⟩

private theorem regroup_arranged {t : Triple} {ts : List Triple} {u v : List Tint}
    (p : Arranged (tripleShape t) u)
    (q : Arranged (tripleShape (mergeParts ts)) v) :
    Arranged (tripleShape (mergeParts (t::ts))) (regroup t (mergeParts ts) u v) := by
  obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := arranged_three p
  obtain ⟨d,e,f,rfl,hd,he,hf⟩ := arranged_three q
  simp only [regroup, ← ha.length_eq, ← hb.length_eq, ← hd.length_eq, ← he.length_eq,
    List.take_left,List.drop_left, merge_cons]
  exact ⟨_,_,rfl,ha.append hd,_,_,rfl,hb.append he,c++f,[],(List.append_nil _).symm,
    hc.append hf,rfl⟩

/-- Combine two permutations on disjoint consecutive ranges. -/
private def combine (t r : Triple) (p q : List Nat) :=
  regroup t r p (q.map (fun i => (tripleShape t).flatten.length + i))

private theorem combine_perm (t r : Triple) {p q : List Nat} {n : Nat}
    (hp : (slots (tripleShape t)).Perm p) (hq : (List.range n).Perm q) :
    (List.range ((tripleShape t).flatten.length+n)).Perm (combine t r p q) := by
  rw [List.range_add]
  exact (hp.append (hq.map _)).trans (regroup_perm _ _ _ _)

private theorem combine_read (t r : Triple) {p q : List Nat} {u v : List Tint}
    (len : u.length = (tripleShape t).flatten.length) (hp : (slots (tripleShape t)).Perm p) :
    readOrder (combine t r p q) (u++v) =
      regroup t r (readOrder p u) (readOrder q v) := by
  unfold readOrder combine
  rw [regroup_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have inside : i < u.length := by
      rw [len]
      exact List.mem_range.mp (hp.mem_iff.mpr hi)
    rw [List.getElem?_append_left inside]
  · rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def, ← len, List.getElem?_append_right (Nat.le_add_right _ i),
      Nat.add_sub_cancel_left]


/-- Enumerate the Cartesian product of the chunk split families, in order. -/
def chunkOrders : List Triple → List (List Nat)
  | [] => [[]]
  | t :: ts =>
    (splitCover (tripleShape t)).flatMap fun p =>
      (chunkOrders ts).map (combine t (mergeParts ts) p)

theorem chunkOrders_length (ts : List Triple) :
    (chunkOrders ts).length = (ts.map (fun t => (splitCover (tripleShape t)).length)).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [chunkOrders, map_product_length, ih, List.map_cons, List.prod_cons]

theorem chunkOrders_bound (ts : List Triple) :
    (chunkOrders ts).length ≤ (ts.map (fun t => orderCap (tripleShape t))).prod := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [chunkOrders, map_product_length, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (splitCover_spec _).2.2 ih

theorem chunkOrders_perm (ts : List Triple) :
    ∀ p ∈ chunkOrders ts,
      (List.range (ts.map (fun t => (tripleShape t).flatten)).flatten.length).Perm p := by
  induction ts with
  | nil =>
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact .nil
  | cons t ts ih =>
    intro z hz
    obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    rw [List.map_cons,List.flatten_cons,List.length_append]
    exact combine_perm _ _ ((splitCover_spec _).2.1 p hp) (ih q hq)

theorem chunkOrders_cover (ts : List Triple) :
    ∀ w : List Tint, Arranged (ts.map (fun t => (tripleShape t).flatten)) w →
      ∃ p ∈ chunkOrders ts, Arranged (tripleShape (mergeParts ts)) (readOrder p w) := by
  induction ts with
  | nil =>
    intro w _
    exact ⟨[], List.mem_singleton_self _, [],[],rfl,.nil,[],[],rfl,.nil,[],[],rfl,.nil,rfl⟩
  | cons t ts ih =>
    intro w h
    obtain ⟨u,v,rfl,perm,tail⟩ := h
    obtain ⟨p,hp,h₁⟩ := (splitCover_spec _).1 _ perm
    obtain ⟨q,hq,h₂⟩ := ih v tail
    refine ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,?_⟩
    rw [combine_read _ _ perm.length_eq ((splitCover_spec _).2.1 _ hp)]
    exact regroup_arranged h₁ h₂

theorem chunkOrders_spec (ts : List Triple) :
    (∀ w : List Tint, Arranged (ts.map (fun t => (tripleShape t).flatten)) w →
      ∃ p ∈ chunkOrders ts, Arranged (tripleShape (mergeParts ts)) (readOrder p w)) ∧
    (∀ p ∈ chunkOrders ts,
      (List.range (ts.map (fun t => (tripleShape t).flatten)).flatten.length).Perm p) ∧
    (chunkOrders ts).length = (ts.map (fun t => (splitCover (tripleShape t)).length)).prod :=
  ⟨chunkOrders_cover ts, chunkOrders_perm ts, chunkOrders_length ts⟩

-- Unequal chunk lengths and absent parts. The second chunk's outer
-- position comes before the first chunk's inner position.
#guard
  let ts : List Triple := [([0],[],[2]), ([1],[0,0],[])]
  (chunkOrders ts).any (fun p => readOrder p [2,0,0,1,0] == [0,1,0,0,2])
#guard chunkOrders [] == [[]]

end MSSC.Covering
