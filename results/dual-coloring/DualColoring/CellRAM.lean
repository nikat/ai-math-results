import DualColoring.CellBits
import DualColoring.CliqueCell
import DualColoring.ProductRAM

/-!
# Costed scalar cells of the local clique table

Each mask contributes a product of tags, gated by a product of active
indicators and a product of nonadjacency indicators.  All three products
are scalar. The instruction sequence depends on the mask and not on which
of the selected slots are active or on the adjacency data.
-/

namespace DualColoring.RAM

open Lean.Grind Lean.Grind.Semiring Square Circuit

variable {Ω F : Type} [CommSemiring F] {A : Mem Ω F}

private theorem tags (p : List Nat) (f : Ω → Nat → F)
    (h : ∀ i ∈ p, A.Has (fun w => f w i)) :
    Build A p.length (fun B => B.Has (fun w => prod (f w) p)) := by
  induction p with
  | nil => exact Build.pure (Has.lit A 1)
  | cons i p ih =>
    rw [List.length_cons]
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))).bind
      fun _ ext v => Build.mul ((h i List.mem_cons_self).mono ext) v

private theorem prod_bit (p : List Nat) (f : Nat → Bool) :
    prod (fun i => (bit (f i) : F)) p = bit (p.all f) := by
  induction p with
  | nil => simp [prod, bit]
  | cons i p ih =>
    rw [prod, ih, List.all_cons]
    cases e : f i <;> simp [bit, zero_mul, one_mul]

private theorem allBits (p : List Nat) (f : Ω → Nat → Bool)
    (h : ∀ i ∈ p, A.Has (fun w => bit (f w i))) :
    Build A p.length (fun B => B.Has (fun w => bit (p.all (f w)))) := by
  simpa only [prod_bit] using tags p (fun w i => bit (f w i)) h

private theorem blockBits (p : List Nat) (adj : Ω → Nat → Nat → Bool)
    (h : ∀ i ∈ p, ∀ j ∈ p, A.Has (fun w => bit (adj w i j))) :
    Build A (p.length*p.length + p.length)
      (fun B => B.Has (fun w => bit (p.all (fun i => p.all (adj w i))))) := by
  have rows := Build.batch p p.length
    (fun i (B : Mem Ω F) => B.Has (fun w => bit (p.all (adj w i))))
    (fun _ {_ _} ext v => v.mono ext)
    (fun i hi => allBits p (fun w => adj w i) (h i hi))
  exact rows.bind fun _ _ v => allBits p (fun w i => p.all (adj w i)) v

variable {G : Ω → Graph} {v N t : Nat} (J : ∀ w, Slots (G w) v N t)

private theorem valid_eq (p : List Nat) (small : ∀ i ∈ p, i < t) (w : Ω) :
    validCell (J w) p =
      (p.all (fun i => decide (i ∈ (J w).active)) &&
        (t :: p).all (fun i => (t :: p).all
          (fun j => !(G w).adj (node (J w) i) (node (J w) j)))) := by
  have he : v :: p.map (slotLeaf (J w)) = (t :: p).map (node (J w)) := by
    rw [List.map_cons, show node (J w) t = v by simp [node]]
    congr 1
    exact List.map_congr_left (fun i hi => by simp [node, Nat.ne_of_lt (small i hi), slotLeaf])
  unfold validCell
  rw [he]
  simp only [List.contains_eq_mem, List.all_map]
  rfl

private theorem gate (a b : Bool) (z : F) :
    (bit a * bit b) * z = if a && b then z else 0 := by
  cases a <;> cases b <;> simp [bit, zero_mul, one_mul]

/-- A scalar cell from the local padded adjacency matrix, active indicators
and edge tags. The extra row and column indexed by t refer to the root. -/
theorem cell (p : List Nat) (len : p.length ≤ t) (small : ∀ i ∈ p, i < t)
    {f : Ω → Sieve.Edge → F}
    (active : ∀ i < t, A.Has (fun w => bit (decide (i ∈ (J w).active))))
    (edges : ∀ i < t+1, ∀ j < t+1,
      A.Has (fun w => bit (!(G w).adj (node (J w) i) (node (J w) j))))
    (tag : ∀ i < t, A.Has (fun w => f w (v,slotLeaf (J w) i))) :
    Build A (4 * (t+1)^2) (fun B => B.Has (fun w =>
      if validCell (J w) p then prod (fun i => f w (v,slotLeaf (J w) i)) p else 0)) := by
  let q := t :: p
  have ok : ∀ i ∈ q, i < t+1 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (small i hi)
  have bound : q.length*q.length + q.length + (p.length + (p.length + (1 + 1))) ≤
      4 * (t+1)^2 := by
    have sq : q.length*q.length ≤ (t+1)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (Nat.succ_le_succ len) (Nat.succ_le_succ len)
    have lin : t+1 ≤ (t+1)^2 := Nat.le_pow (by decide)
    simp only [q, List.length_cons] at *
    omega
  refine Build.weaken ?_ bound
  refine (blockBits q (fun w i j => !(G w).adj (node (J w) i) (node (J w) j))
    (fun i hi j hj => edges _ (ok i hi) _ (ok j hj))).bind fun _ e hblock => ?_
  refine (allBits p (fun w i => decide (i ∈ (J w).active))
    (fun i hi => (active i (small i hi)).mono e)).bind fun _ e' hact => ?_
  refine (tags p (fun w i => f w (v,slotLeaf (J w) i))
    (fun i hi => ((tag i (small i hi)).mono e).mono e')).bind fun _ e'' htag => ?_
  refine (Build.mul (hact.mono e'') ((hblock.mono e').mono e'')).bind fun _ ext h => ?_
  refine (Build.mul h (htag.mono ext)).map fun _ _ res => ?_
  simp only [gate, q] at res
  simp only [valid_eq J p small]
  exact res

open Convolution Projection

/-- Materialize all coefficients without looping over the cliques separately. -/
theorem cellsStored (ct : ∀ a : F, a + a = 0) {f : Ω → Sieve.Edge → F}
    (active : ∀ i < t, A.Has (fun w => bit (decide (i ∈ (J w).active))))
    (edges : ∀ i < t+1, ∀ j < t+1,
      A.Has (fun w => bit (!(G w).adj (node (J w) i) (node (J w) j))))
    (tag : ∀ i < t, A.Has (fun w => f w (v,slotLeaf (J w) i))) :
    Build A (4 * (t+1)^2 * 2^t) (fun B => Stored ct t B (fun w =>
      1 + total ((G w).choices.atRoot v)
        (weight (gen (tower ct t).model ∘ (J w).slot) ((tower ct t).model.y (f w)) v))) := by
  have cells := Build.batch (masks (layout t)) (4 * (t+1)^2)
    (fun s (B : Mem Ω F) => B.Has (fun w => cliqueCell (J w) (f w) s))
    (fun _ {_ _} e v => v.mono e)
    (fun s hs => by
      have len : (positions t s).length ≤ t := by
        simpa only [positions, List.length_map, layout, List.length_reverse, List.length_range]
          using (mem_masks.mp hs).length_le
      have small : ∀ i ∈ positions t s, i < t := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        have : j < t := by simpa [layout] using mask_subset hs hj
        omega
      exact cell J _ len small (f := f) active edges tag)
  have len : (masks (layout t)).length = 2^t := by simp [masks_length, layout]
  rw [len, Nat.mul_comm] at cells
  refine cells.map fun _ _ all s hs => ?_
  simp only [coeff_clique_cell ct _ _ s hs]
  exact all s hs

end DualColoring.RAM
