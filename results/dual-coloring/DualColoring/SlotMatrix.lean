import DualColoring.RAM
import DualColoring.CellBits
import DualColoring.CliqueCell

/-!
# Computing the slot incidence matrix from the graph

The stable partition in makeSlots is a filter of a fixed sequence of
at most 2N candidates. For each vertex we scan that sequence backwards,
maintaining an indicator for each of the first t output positions. A
retained candidate shifts the indicators right by one and inserts its
own indicator at position zero. Selection is arithmetic in characteristic
two. No instruction address depends on a vertex of the resulting list.
-/

namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring Square

variable {Ω F : Type} [CommSemiring F] {A : Mem Ω F}
variable (ct : ∀ x : F, x + x = 0) {t N v : Nat}

include ct

private theorem mux_eq (b : Bool) (x y : F) :
    bit b * (x+y) + y = if b then x else y := by
  cases b
  · change 0 * (x+y) + y = y
    rw [zero_mul, add_comm, add_zero]
  · change 1 * (x+y) + y = x
    rw [one_mul, add_assoc, ct, add_zero]

private theorem mux (g : Ω → Bool) {x y : Ω → F}
    (hg : Build A 1 (fun B => B.Has (fun w => bit (g w))))
    (hx : A.Has x) (hy : A.Has y) :
    Build A 4 (fun B => B.Has (fun w => if g w then x w else y w)) := by
  simp only [← mux_eq ct]
  refine Build.bind (d := 3) hg fun _ e b => ?_
  refine Build.bind (d := 2) (Build.add (hx.mono e) (hy.mono e)) fun _ e' s => ?_
  refine Build.bind (d := 1) (Build.mul (b.mono e') s) fun _ e'' m => ?_
  exact Build.add m (((hy.mono e).mono e').mono e'')

private abbrev Candidate (Ω : Type) := (Ω → Bool) × Nat

private def pack (xs : List (Candidate Ω)) (w : Ω) : List Nat :=
  (xs.filter (fun a => a.1 w)).map Prod.snd

private def hits (u i : Nat) (l : List Nat) : Bool := decide (l[i]?.getD 0 = u)

private theorem scan_cell (xs : List (Candidate Ω)) (a : Candidate Ω) (u i : Nat)
    (hg : Build A 1 (fun B => B.Has (fun w => bit (a.1 w))))
    (havePos : ∀ j ≤ i, A.Has (fun w => bit (hits u j (pack xs w)))) :
    Build A 4 (fun B => B.Has (fun w => bit (hits u i (pack (a::xs) w)))) := by
  have cons : A.Has (fun w => bit (hits u i (a.2 :: pack xs w))) := by
    cases i with
    | zero => exact Has.lit A (bit (decide (a.2 = u)))
    | succ i => exact havePos _ (Nat.le_succ i)
  refine (mux ct a.1 hg cons (havePos i (Nat.le_refl _))).map fun B _ h => ?_
  have eq (w : Ω) : (bit (hits u i (pack (a::xs) w)) : F) =
      if a.1 w then bit (hits u i (a.2 :: pack xs w)) else bit (hits u i (pack xs w)) := by
    cases e : a.1 w <;> simp [pack,e]
  simp only [eq]
  exact h

private theorem scan (xs : List (Candidate Ω)) (u t : Nat)
    (hg : ∀ a ∈ xs, Build A 1 (fun B => B.Has (fun w => bit (a.1 w)))) :
    Build A (xs.length * (t * 4))
      (fun B => ∀ i < t, B.Has (fun w => bit (hits u i (pack xs w)))) := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact Build.pure (fun i _ => Has.lit A (bit (hits u i [])))
  | cons a xs ih =>
    rw [List.length_cons, Nat.succ_mul]
    refine (ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))).bind fun B e h => ?_
    have ga := (hg a List.mem_cons_self).lift e (fun e' b => b.mono e')
    have batch := Build.batch (List.range t) 4
      (fun i (C : Mem Ω F) => C.Has (fun w => bit (hits u i (pack (a::xs) w))))
      (fun _ {_ _} e' b => b.mono e')
      (fun i hi => scan_cell ct xs a u i ga
        (fun j hj => h j (Nat.lt_of_le_of_lt hj (List.mem_range.mp hi))))
    simpa only [List.length_range, List.mem_range] using batch

omit ct

private def candidates (G : Ω → Graph) (v N : Nat) : List (Candidate Ω) :=
  (List.range v).map (fun j => (fun w => (G w).complement.adj v j, j)) ++
    ((List.range v).map (fun j => (fun w => !(G w).complement.adj v j, j)) ++
      (List.range (N-v)).map (fun j => (fun _ => true, v+j)))

private theorem candidates_eq (G : Ω → Graph) (v N : Nat) (w : Ω) :
    pack (candidates G v N) w =
      (G w).earlierNeighbors v ++
        ((List.range v).filter (fun j => !(G w).complement.adj v j) ++
         (List.range (N-v)).map (fun j => v+j)) := by
  simp [pack, candidates, List.filter_map, Function.comp_def, Graph.earlierNeighbors]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

private theorem candidates_le (G : Ω → Graph) (hv : v < N) :
    (candidates G v N).length ≤ 2*N := by
  simp only [candidates, List.length_append, List.length_map, List.length_range]
  omega

private theorem leaf_eq (G : Ω → Graph) (hv : v < N) (ht : t ≤ N)
    (w : Ω) (hd : (G w).complement.degree (List.range N) v < t) {i : Nat} (hi : i < t) :
    slotLeaf (makeSlots (G w) hv ht hd) i = (pack (candidates G v N) w)[i]?.getD 0 := by
  rw [candidates_eq]
  simp only [slotLeaf, makeSlots, List.getElem?_take, if_pos hi]

include ct

private theorem bit_not (x : Bool) : (bit (!x) : F) = bit x + 1 := by
  cases x
  · exact (show (0 : F) + 1 = 1 by rw [add_comm, add_zero]).symm
  · exact (ct 1).symm

private theorem candidates_bits (G : Ω → Graph) (hv : v < N)
    (adj : ∀ i < N, ∀ j < N, A.Has (fun w => bit ((G w).adj i j))) :
    ∀ a ∈ candidates G v N, Build A 1 (fun B => B.Has (fun w => bit (a.1 w))) := by
  intro a ha
  rw [candidates, List.mem_append, List.mem_append] at ha
  rcases ha with h | h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have l := List.mem_range.mp hj
    simp only [Graph.complement, bne_iff_ne.mpr (Nat.ne_of_gt l), Bool.true_and, bit_not ct]
    exact Build.add (adj v hv j (Nat.lt_trans l hv)) (Has.lit A 1)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have l := List.mem_range.mp hj
    simp only [Graph.complement, bne_iff_ne.mpr (Nat.ne_of_gt l), Bool.true_and, Bool.not_not]
    exact (Build.pure (adj v hv j (Nat.lt_trans l hv))).weaken (Nat.zero_le _)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact (Build.pure (Has.lit A (bit true))).weaken (Nat.zero_le _)

/-- In fact at most 8N³ scalar instructions suffice for an entire matrix
at a root. This includes the Boolean control signals for the scan. -/
theorem slotMatrixCubic {G : Ω → Graph} (hv : v < N) (ht : t ≤ N)
    (deg : ∀ w, ∀ j < N, (G w).complement.degree (List.range N) j < t)
    (adj : ∀ i < N, ∀ j < N, A.Has (fun w => bit ((G w).adj i j))) :
    Build A (8 * N^3) (fun B => ∀ i < t, ∀ u < N, B.Has (fun w =>
      bit (decide (slotLeaf (makeSlots (G w) hv ht (deg w v hv)) i = u)))) := by
  let xs := candidates G v N
  have h := Build.batch (List.range N) (xs.length * (t * 4))
    (fun u (B : Mem Ω F) => ∀ i < t, B.Has (fun w => bit (hits u i (pack xs w))))
    (fun _ {_ _} e r i hi => (r i hi).mono e)
    (fun u _ => scan ct xs u t (candidates_bits ct G hv adj))
  rw [List.length_range] at h
  have cost : N * (xs.length * (t * 4)) ≤ 8 * N^3 := by
    calc
      _ ≤ N * ((2*N) * (N*4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (candidates_le G hv) (Nat.mul_le_mul_right 4 ht))
      _ = _ := by grind
  refine (h.weaken cost).map fun B _ res i hi u hu => ?_
  simp only [leaf_eq G hv ht _ _ hi]
  exact res u (List.mem_range.mpr hu) i hi

/-- A common polynomial budget for combining the preprocessing steps. -/
theorem slotMatrix {G : Ω → Graph} (hv : v < N) (ht : t ≤ N)
    (deg : ∀ w, ∀ j < N, (G w).complement.degree (List.range N) j < t)
    (adj : ∀ i < N, ∀ j < N, A.Has (fun w => bit ((G w).adj i j))) :
    Build A (100 * (N+1)^6) (fun B => ∀ i < t, ∀ u < N, B.Has (fun w =>
      bit (decide (slotLeaf (makeSlots (G w) hv ht (deg w v hv)) i = u)))) := by
  refine (slotMatrixCubic ct hv ht deg adj).weaken ?_
  exact Nat.mul_le_mul (by decide) (Nat.le_trans
    (Nat.pow_le_pow_left (Nat.le_succ N) 3)
    (Nat.pow_le_pow_right (Nat.succ_pos N) (by decide)))

omit ct

/-- Active coordinates are precisely the earlier nonneighbors of v.
This recognition rule depends only on the incidence matrix and graph. -/
theorem slot_active_iff (G : Graph) (hv : v < N) (ht : t ≤ N)
    (hd : G.complement.degree (List.range N) v < t) (i : Nat) (hi : i < t) :
    i ∈ (makeSlots G hv ht hd).active ↔
      slotLeaf (makeSlots G hv ht hd) i < v ∧
      G.adj v (slotLeaf (makeSlots G hv ht hd) i) = false := by
  let J := makeSlots G hv ht hd
  let U := G.earlierNeighbors v
  let R := (List.range v).filter (fun j => !G.complement.adj v j) ++
    (List.range (N-v)).map (fun j => v+j)
  let u := slotLeaf J i
  have h : (U ++ R)[i]? = some u := by
    have hi' : i < J.points.length := by rw [J.length]; exact hi
    have e : J.points[i]? = some u := by
      unfold u slotLeaf
      rw [List.getElem?_eq_getElem hi']
      rfl
    change ((U ++ R).take t)[i]? = some u at e
    rwa [List.getElem?_take, if_pos hi] at e
  change i ∈ List.range U.length ↔ u < v ∧ G.adj v u = false
  rw [List.mem_range]
  constructor
  · intro he
    rw [List.getElem?_append_left he] at h
    have m : u ∈ U := List.mem_iff_getElem?.mpr ⟨i,h⟩
    have ⟨hu,hc⟩ := List.mem_filter.mp m
    exact ⟨List.mem_range.mp hu, by simpa [Graph.complement] using (Bool.and_eq_true _ _).mp hc |>.2⟩
  · rintro ⟨h1,h2⟩
    apply Nat.lt_of_not_ge
    intro he
    rw [List.getElem?_append_right he] at h
    have m : u ∈ R := List.mem_iff_getElem?.mpr ⟨_,h⟩
    rcases List.mem_append.mp m with hm | hm
    · have reject := (List.mem_filter.mp hm).2
      simp [Graph.complement, Nat.ne_of_gt h1, h2] at reject
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hm
      omega

end DualColoring.RAM
