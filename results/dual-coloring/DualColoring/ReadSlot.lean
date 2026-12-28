import DualColoring.CellRAM
import DualColoring.SelectRAM
import DualColoring.RowSetupRAM

/-!
# Reading the local data from the graph and slot incidence

A fixed scan of a row, weighted by a slot's incidence vector, reads the
field element at that slot. Two nested scans gather an adjacency bit.
All remaining inputs to the basis changes, clique tests and selections
of cached roots are obtained using the same fixed instruction schedule.
-/

namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring Square

variable {Ω F : Type} [Field F] {A B : Mem Ω F} {v N t : Nat}
    {G : Ω → Graph} {J : ∀ w, Slots (G w) v N t}
    {tag : Ω → Sieve.Edge → F} {a : Nat → F}

/-- Inputs needed by the clique cells, cache selections and row programs. -/
def ReadySlots (J : ∀ w, Slots (G w) v N t) (tag : Ω → Sieve.Edge → F)
    (a : Nat → F) (B : Mem Ω F) : Prop :=
  (∀ i < t, B.Has (fun w => bit (decide (i ∈ (J w).active)))) ∧
  (∀ i < t+1, ∀ j < t+1,
    B.Has (fun w => bit (!(G w).adj (node (J w) i) (node (J w) j)))) ∧
  (∀ i < t, B.Has (fun w => tag w (v,slotLeaf (J w) i))) ∧
  (∀ i < t, ∀ u < v, ∀ b : Bool,
    B.Has (fun w => bit (choose (J w) i u == b))) ∧
  (∀ i < t, B.Has (fun w => ((J w).points.map a)[i]?.getD 0))

theorem ReadySlots.mono (h : ReadySlots J tag a A) (e : A ≤ B) :
    ReadySlots J tag a B :=
  ⟨fun i hi => (h.1 i hi).mono e,
   fun i hi j hj => (h.2.1 i hi j hj).mono e,
   fun i hi => (h.2.2.1 i hi).mono e,
   fun i hi u hu b => (h.2.2.2.1 i hi u hu b).mono e,
   fun i hi => (h.2.2.2.2 i hi).mono e⟩

private theorem read_succ (i n : Nat) (y : Nat → F) :
    (if i < n+1 then y i else 0) = (if i < n then y i else 0) +
      bit (decide (i = n)) * y n := by
  by_cases e : i = n
  · subst i
    simp [bit, one_mul, add_comm (0 : F), add_zero]
  · have h : i < n+1 ↔ i < n := by omega
    simp [bit, e, h, zero_mul, add_zero]

/-- A scan of N cells costs N multiplications and N additions. -/
theorem Build.gather {idx : Ω → Nat} {y : Ω → Nat → F}
    (bound : ∀ w, idx w < N)
    (sel : ∀ u < N, A.Has (fun w => bit (decide (idx w = u))))
    (hy : ∀ u < N, A.Has (fun w => y w u)) :
    Build A (N*2) (fun B => B.Has (fun w => y w (idx w))) := by
  suffices h : ∀ n ≤ N, Build A (n*2)
      (fun B => B.Has (fun w => if idx w < n then y w (idx w) else 0)) by
    simpa only [bound, ↓reduceIte] using h N (Nat.le_refl N)
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte]
    exact Build.pure (Has.lit _ 0)
  | succ n ih =>
    intro hn
    simp only [read_succ]
    rw [Nat.succ_mul]
    refine (ih (Nat.le_of_lt hn)).bind fun _ e z => ?_
    exact (Build.mul ((sel n hn).mono e) ((hy n hn).mono e)).bind fun _ f m =>
      Build.add (z.mono f) m

private theorem complement (ct : ∀ x : F, x+x=0) {b : Ω → Bool}
    (hb : A.Has (fun w => bit (b w))) :
    Build A 1 (fun B => B.Has (fun w => bit (!(b w)))) := by
  have flip (z : Bool) : (bit (!z) : F) = 1 + bit z := by
    cases z <;> simp [bit, ct, add_zero]
  simp only [flip]
  exact Build.add (Has.lit A 1) hb

theorem leaf_bound {g : Graph} {i : Nat} (j : Slots g v N t) (hi : i < t) : slotLeaf j i < N := by
  have h : i < j.points.length := by rw [j.length]; exact hi
  rw [slotLeaf, List.getElem?_eq_getElem h, Option.getD_some]
  exact j.bound _ (List.getElem_mem h)

private theorem node_bound {g : Graph} (j : Slots g v N t)
    (hv : v < N) (hi : i < t+1) : node j i < N := by
  by_cases e : i = t
  · simpa [node,e] using hv
  · rw [node, if_neg e]
    exact leaf_bound j (i := i) (by omega)

private theorem node_sel (hi : i < t+1)
    (inc : ∀ i < t, ∀ u < N, A.Has (fun w => bit (decide (slotLeaf (J w) i = u)))) :
    ∀ u < N, A.Has (fun w => bit (decide (node (J w) i = u))) := by
  intro u hu
  by_cases e : i = t
  · simp only [node, e, ↓reduceIte]
    exact Has.lit A _
  · simp only [node, if_neg e]
    exact inc i (by omega) u hu

private theorem read_edge (ct : ∀ x : F, x+x=0)
    (hv : v < N) (hi : i < t+1) (hj : j < t+1)
    (adj : ∀ u < N, ∀ r < N, A.Has (fun w => bit ((G w).adj u r)))
    (inc : ∀ i < t, ∀ u < N, A.Has (fun w => bit (decide (slotLeaf (J w) i = u)))) :
    Build A (N*(N*2)+(N*2+1))
      (fun B => B.Has (fun w => bit (!(G w).adj (node (J w) i) (node (J w) j)))) := by
  have rows := Build.batch (List.range N) (N*2)
    (fun u (B : Mem Ω F) => B.Has (fun w => bit ((G w).adj u (node (J w) j))))
    (fun _ {_ _} e h => h.mono e)
    (fun u hu => Build.gather (y := fun w r => bit ((G w).adj u r))
      (fun w => node_bound (J w) hv hj) (node_sel hj inc) (adj u (List.mem_range.mp hu)))
  rw [List.length_range] at rows
  refine rows.bind fun B ext ready => ?_
  refine (Build.gather (y := fun w u => bit ((G w).adj u (node (J w) j)))
    (fun w => node_bound (J w) hv hi) (fun u hu => (node_sel hi inc u hu).mono ext)
    (fun u hu => ready u (List.mem_range.mpr hu))).bind fun _ _ h => ?_
  exact complement ct h

private theorem read_active (hi : i < t)
    (early : ∀ w i, i < t → (i ∈ (J w).active ↔
      slotLeaf (J w) i < v ∧ (G w).adj v (slotLeaf (J w) i) = false))
    (inc : ∀ i < t, ∀ u < N, A.Has (fun w => bit (decide (slotLeaf (J w) i = u))))
    (ne : A.Has (fun w => bit (!(G w).adj (node (J w) t) (node (J w) i)))) :
    Build A (N*2+1) (fun B => B.Has (fun w => bit (decide (i ∈ (J w).active)))) := by
  have eq (w : Ω) : (bit (decide (i ∈ (J w).active)) : F) =
      bit (decide (slotLeaf (J w) i < v)) *
        bit (!(G w).adj (node (J w) t) (node (J w) i)) := by
    simp only [bit, decide_eq_true_eq, early w i hi, node, if_neg (Nat.ne_of_lt hi),
      ↓reduceIte, Bool.not_eq_true', slotLeaf]
    split <;> split <;> simp_all [zero_mul, one_mul, mul_zero]
  simp only [eq]
  exact (Build.gather (y := fun _ u => bit (decide (u < v)))
    (fun w => leaf_bound (J w) hi) (inc i hi) (fun _ _ => Has.lit A _)).bind
      fun _ e h => Build.mul h (ne.mono e)

private theorem read_choose (ct : ∀ x : F, x+x=0)
    (act : A.Has (fun w => bit (decide (i ∈ (J w).active))))
    (inc : A.Has (fun w => bit (decide (slotLeaf (J w) i = u)))) :
    Build A 2 (fun B => ∀ b : Bool, B.Has (fun w => bit (choose (J w) i u == b))) := by
  have eq (w : Ω) : (bit (choose (J w) i u) : F) =
      bit (decide (i ∈ (J w).active)) * bit (decide (slotLeaf (J w) i = u)) := by
    by_cases h : i ∈ (J w).active
    · simp [bit, choose, h, one_mul]
    · simp [bit, choose, h, zero_mul]
  have pair : Build A 1 (fun B => B.Has (fun w => bit (choose (J w) i u))) := by
    simp only [eq]
    exact Build.mul act inc
  refine pair.bind (d := 1) fun _ _ h => ?_
  refine (complement ct h).map fun _ e hn b => ?_
  cases b
  · simpa using hn
  · simpa using h.mono e

private theorem read_point (a : Nat → F) (hi : i < t)
    (inc : ∀ u < N, A.Has (fun w => bit (decide (slotLeaf (J w) i = u)))) :
    Build A (N*2) (fun B => B.Has (fun w => ((J w).points.map a)[i]?.getD 0)) := by
  have eq (w : Ω) : ((J w).points.map a)[i]?.getD 0 = a (slotLeaf (J w) i) := by
    have h : i < (J w).points.length := by rw [(J w).length]; exact hi
    simp [slotLeaf, List.getElem?_map, List.getElem?_eq_getElem h]
  simp only [eq]
  exact Build.gather (y := fun _ => a) (fun w => leaf_bound (J w) hi)
    inc (fun _ _ => Has.lit A _)

private theorem indexed (n c : Nat) (P : Nat → Mem Ω F → Prop)
    (mono : ∀ i {B C}, B ≤ C → P i B → P i C)
    (each : ∀ i < n, Build A c (P i)) :
    Build A (n*c) (fun B => ∀ i < n, P i B) := by
  simpa only [List.length_range, List.mem_range] using
    Build.batch (List.range n) c P mono (fun i hi => each i (List.mem_range.mp hi))

private theorem slot_bound (hv : v < N) (ht : t ≤ N) :
    (t+1)*((t+1)*(N*(N*2)+(N*2+1))) +
      (t*(N*2+1) + (t*(N*2) + (t*(v*2) + t*(N*2)))) ≤ 100*(N+1)^6 := by
  calc
    _ ≤ (N+1)*((N+1)*(N*(N*2)+(N*2+1))) +
      (N*(N*2+1) + (N*(N*2) + (N*(N*2) + N*(N*2)))) := by
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ ht)
          (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)))
          (Nat.add_le_add (Nat.mul_le_mul_right _ ht)
            (Nat.add_le_add (Nat.mul_le_mul_right _ ht)
              (Nat.add_le_add (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ (Nat.le_of_lt hv)))
                (Nat.mul_le_mul_right _ ht))))
    _ ≤ _ := by grind

/-- The incidence vectors identify the vertices assigned to the t slots.
The active slots are exactly the earlier complement neighbors. -/
theorem readSlots (ct : ∀ x : F, x+x=0) (J : ∀ w, Slots (G w) v N t)
    (tag : Ω → Sieve.Edge → F) (a : Nat → F) (hv : v < N) (ht : t ≤ N)
    (adj : ∀ i < N, ∀ j < N, A.Has (fun w => bit ((G w).adj i j)))
    (tags : ∀ i < N, ∀ j < N, A.Has (fun w => tag w (i,j)))
    (inc : ∀ i < t, ∀ u < N, A.Has (fun w => bit (decide (slotLeaf (J w) i = u))))
    (early : ∀ w i, i < t → (i ∈ (J w).active ↔
      slotLeaf (J w) i < v ∧ (G w).adj v (slotLeaf (J w) i) = false)) :
    Build A (100*(N+1)^6) (ReadySlots J tag a) := by
  have edges := indexed (t+1) ((t+1)*(N*(N*2)+(N*2+1)))
    (fun i (B : Mem Ω F) => ∀ j < t+1,
      B.Has (fun w => bit (!(G w).adj (node (J w) i) (node (J w) j))))
    (fun _ {_ _} e h j hj => (h j hj).mono e)
    (fun i hi => indexed (t+1) (N*(N*2)+(N*2+1))
      (fun j (B : Mem Ω F) => B.Has (fun w => bit (!(G w).adj (node (J w) i) (node (J w) j))))
      (fun _ {_ _} e h => h.mono e) (fun _ hj => read_edge ct hv hi hj adj inc))
  refine Build.weaken ?_ (slot_bound hv ht)
  refine edges.bind fun B e hb => ?_
  have active := indexed t (N*2+1)
    (fun i (C : Mem Ω F) => C.Has (fun w => bit (decide (i ∈ (J w).active))))
    (fun _ {_ _} f h => h.mono f)
    (fun i hi => read_active hi early (fun j hj u hu => (inc j hj u hu).mono e)
      (hb t (Nat.lt_succ_self t) i (Nat.lt_succ_of_lt hi)))
  refine active.bind fun C f hc => ?_
  have ec := Mem.trans e f
  have readTags := indexed t (N*2)
    (fun i (D : Mem Ω F) => D.Has (fun w => tag w (v,slotLeaf (J w) i)))
    (fun _ {_ _} g h => h.mono g)
    (fun i hi => Build.gather (y := fun w u => tag w (v,u))
      (fun w => leaf_bound (J w) hi) (fun u hu => (inc i hi u hu).mono ec)
      (fun u hu => (tags v hv u hu).mono ec))
  refine readTags.bind fun D g hd => ?_
  have ed := Mem.trans ec g
  have sel := indexed t (v*2)
    (fun i (E : Mem Ω F) => ∀ u < v, ∀ b : Bool,
      E.Has (fun w => bit (choose (J w) i u == b)))
    (fun _ {_ _} k h u hu b => (h u hu b).mono k)
    (fun i hi => indexed v 2
      (fun u (E : Mem Ω F) => ∀ b : Bool, E.Has (fun w => bit (choose (J w) i u == b)))
      (fun _ {_ _} k h b => (h b).mono k)
      (fun u hu => read_choose ct ((hc i hi).mono g) ((inc i hi u (Nat.lt_trans hu hv)).mono ed)))
  refine sel.bind fun E k he => ?_
  have ee := Mem.trans ed k
  have points := indexed t (N*2)
    (fun i (Z : Mem Ω F) => Z.Has (fun w => ((J w).points.map a)[i]?.getD 0))
    (fun _ {_ _} q h => h.mono q)
    (fun i hi => read_point a hi (fun u hu => (inc i hi u hu).mono ee))
  refine points.map fun Z q hz => ?_
  have dz := Mem.trans k q
  have cz := Mem.trans g dz
  have bz := Mem.trans f cz
  exact ⟨fun i hi => (hc i hi).mono cz, fun i hi j hj => (hb i hi j hj).mono bz,
    fun i hi => (hd i hi).mono dz, fun i hi u hu b => (he i hi u hu b).mono q, hz⟩

end DualColoring.RAM
