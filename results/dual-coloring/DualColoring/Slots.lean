import DualColoring.Choices

/-!
# Assigning vertices to basis coordinates

Complete the earlier complement neighbors to a list of exactly t distinct
vertices. This gives a square interpolation problem. Only the initial
coordinates assigned to earlier neighbors participate in the substitution.
-/

namespace DualColoring

structure Slots (G : Graph) (v N t : Nat) where
  points : List Nat
  length : points.length = t
  nodup : points.Nodup
  bound : ∀ i ∈ points, i < N
  active : List Nat
  distinct : active.Nodup
  slot : Nat → Nat
  small : ∀ i ∈ active, i < t
  below : ∀ i ∈ active, points[i]?.getD 0 < v
  covers : ∀ q ∈ G.choices.atRoot v, ∀ u ∈ q,
    slot u ∈ active ∧ points[slot u]?.getD 0 = u
  size : active.length ≤ G.complement.degree (List.range N) v

private theorem lookup_pos {l : List Nat} {u : Nat} (h : u ∈ l) :
    l[l.idxOf u]? = some u := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases eq : u = x
    · subst u
      simp
    · have hu := (List.mem_cons.mp h).resolve_left eq
      rw [List.idxOf_cons, show (x == u) = false by simp [Ne.symm eq]]
      exact ih hu

/-- Put earlier neighbors first, then the other earlier vertices, then v
and the later vertices. Cut the resulting permutation after t entries. -/
def makeSlots (G : Graph) {v N t : Nat} (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) : Slots G v N t := by
  let U := G.earlierNeighbors v
  let rest := (List.range v).filter (fun i => !G.complement.adj v i) ++
    (List.range (N-v)).map (fun i => v + i)
  let points := (U ++ rest).take t
  have perm : (U ++ rest).Perm (List.range N) := by
    have p := (List.filter_append_perm (G.complement.adj v) (List.range v)).append_right
      ((List.range (N-v)).map (fun i => v + i))
    rw [List.append_assoc, ← List.range_add, Nat.add_sub_of_le (Nat.le_of_lt hv)] at p
    exact p
  have sz : U.length ≤ G.complement.degree (List.range N) v :=
    G.earlier_length_le_degree (Nat.le_of_lt hv)
  have lt : U.length < t := Nat.lt_of_le_of_lt sz hd
  have get (i : Nat) (hi : i < U.length) : points[i]? = U[i]? := by
    unfold points
    rw [List.getElem?_take, if_pos (Nat.lt_trans hi lt), List.getElem?_append_left hi]
  refine {
    points := points
    length := ?_
    nodup := List.Nodup.sublist (List.take_sublist _ _) (perm.symm.nodup List.nodup_range)
    bound := fun i hi => List.mem_range.mp (perm.subset (List.mem_of_mem_take hi))
    active := List.range U.length
    distinct := List.nodup_range
    slot := fun u => U.idxOf u
    small := fun i hi => Nat.lt_trans (List.mem_range.mp hi) lt
    below := ?_
    covers := ?_
    size := by rw [List.length_range]; exact sz
  }
  · unfold points
    rw [List.length_take, perm.length_eq, List.length_range, Nat.min_eq_left ht]
  · intro i hi
    have hi' := List.mem_range.mp hi
    have mem : U[i] ∈ U := List.getElem_mem hi'
    rw [get i hi', List.getElem?_eq_getElem hi', Option.getD_some]
    exact List.mem_range.mp (List.mem_filter.mp mem).1
  · intro q hq u hu
    obtain ⟨_, _, early, blk⟩ := G.mem_choices.mp hq
    have hlt := early u hu
    have edge := ((G.block_iff _).mp blk).2 v (by simp) u (by simp [hu]) (Nat.ne_of_gt hlt)
    have mem : u ∈ U := List.mem_filter.mpr ⟨List.mem_range.mpr hlt, edge⟩
    have pos := List.idxOf_lt_length_of_mem mem
    exact ⟨List.mem_range.mpr pos, by rw [get _ pos, lookup_pos mem, Option.getD_some]⟩

end DualColoring
