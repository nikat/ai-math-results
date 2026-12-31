import MSSC.TierCells

/-! If each slice is either observed in full or hidden in full, every
realized cell key has the same number of free right assignments. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)

/-- Observed slices contribute one assignment. For hidden slices the
second operand chooses its quota among the target's set bits. -/
def capacityOf (r : Roles) : List (Fin n) → Shape → Nat
  | _, [] => 1
  | xs, q::B =>
      (if (xs.take q.length).all F then 1 else ways (target r q) (second r q)) *
        capacityOf r (xs.drop q.length) B

def capacity := capacityOf F s.r (positions n s.order) s.B

private theorem capacityOf_pos (r : Roles) (xs : List (Fin n)) (B : Shape) :
    0 < capacityOf F r xs B := by
  induction B generalizing xs with
  | nil => exact Nat.zero_lt_one
  | cons q B ih =>
    rw [capacityOf]
    apply Nat.mul_pos _ (ih _)
    split
    · exact Nat.zero_lt_one
    · exact (ways_pos _ _).mpr (Nat.le_add_left _ _)

theorem capacity_pos : 0 < s.capacity F :=
  capacityOf_pos F s.r _ _

private theorem capacityOf_le (r : Roles) (xs : List (Fin n)) (B : Shape) :
    capacityOf F r xs B ≤ 2^B.flatten.length := by
  induction B generalizing xs with
  | nil => exact Nat.le_refl _
  | cons q B ih =>
    rw [capacityOf,List.flatten_cons,List.length_append,Nat.pow_add]
    apply Nat.mul_le_mul _ (ih _)
    split
    · exact Nat.two_pow_pos _
    · exact Nat.le_trans (ways_le _ _) (Nat.pow_le_pow_right (by decide) (target_le r q))

theorem capacity_le : s.capacity F ≤ 2^n := by
  simpa only [s.len,capacity] using capacityOf_le F s.r (positions n s.order) s.B

private theorem fits {J : Index n} {ps : List (Part n)} (layer : Layer ps J) :
    ps.all (fun p => decide (p.positions.countP
      (bitsOf (mask fun i => F i && bitsOf J i)) ≤ p.quota)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  rw [decide_eq_true_eq,← layer p hp]
  have eq : bitsOf (mask fun i => F i && bitsOf J i) = (fun i => F i && bitsOf J i) :=
    funext fun i => mask_bit _ _
  rw [eq,List.countP_eq_length_filter,List.countP_eq_length_filter,← List.filter_filter]
  exact List.length_filter_le _ _

private theorem count_piece {xs : List (Fin n)} {T J : Index n} {t u : Nat}
    (ht : xs.countP (bitsOf T) = t) (hj : xs.countP (bitsOf J) = u)
    (whole : ∀ i ∈ xs, ∀ j ∈ xs, F i = F j) :
    ((Part.remaining (mask fun i => F i && bitsOf J i) (fun i => !F i && bitsOf T i)
      ⟨xs,u⟩).piece).count = if xs.all F then 1 else ways t u := by
  simp only [Piece.count,Part.piece,Part.remaining,weights,List.length_map,
    ← List.countP_eq_length_filter]
  split
  · rename_i seen
    have eq : xs.countP (bitsOf (mask fun i => F i && bitsOf J i)) =
        xs.countP (bitsOf J) := by
      apply List.countP_congr
      intro i hi
      rw [show bitsOf (mask fun i => F i && bitsOf J i) i = (F i && bitsOf J i)
        from mask_bit _ _,(List.all_eq_true.mp seen) i hi,Bool.true_and]
    rw [eq,hj,Nat.sub_self,ways_nil]
  · rename_i hidden
    have off (i : Fin n) (hi : i ∈ xs) : F i = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hidden (List.all_eq_true.mpr fun j hj => (whole j hj i hi).trans h)
    have empty : xs.countP (bitsOf (mask fun i => F i && bitsOf J i)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro i hi
      simp [bitsOf,mask_bit,off i hi]
    have eq : xs.countP (fun i => !F i && bitsOf T i) = xs.countP (bitsOf T) := by
      apply List.countP_congr
      intro i hi
      simp [off i hi]
    rw [empty,Nat.sub_zero,eq,ht]

private theorem volume_remaining (r : Roles) {xs : List (Fin n)} {B : Shape}
    {T J : Index n} (ht : Layer (parts (target r) xs B) T)
    (hj : Layer (parts (second r) xs B) J)
    (whole : ∀ p ∈ parts (second r) xs B, ∀ i ∈ p.positions, ∀ j ∈ p.positions, F i = F j) :
    volume (((parts (second r) xs B).map
      (Part.remaining (mask fun i => F i && bitsOf J i)
        (fun i => !F i && bitsOf T i))).map Part.piece) = capacityOf F r xs B := by
  induction B generalizing xs with
  | nil => rfl
  | cons q B ih =>
    rw [parts,layer_cons] at ht hj
    rw [parts,List.forall_mem_cons] at whole
    rw [parts,List.map_cons,List.map_cons,volume_cons,capacityOf,
      ih ht.2 hj.2 whole.2,count_piece F ht.1 hj.1 whole.1]

theorem freeParts_volume {k : Label n} (hk : k ∈ s.cellKeys F)
    (whole : ∀ p ∈ s.jp, ∀ i ∈ p.positions, ∀ j ∈ p.positions, F i = F j) :
    volume ((freeParts k.2 (fun i => !F i && bitsOf k.1 i) s.jp).map Part.piece) =
      s.capacity F := by
  obtain ⟨x,hx,rfl⟩ := (s.mem_cellKeys F).mp hk
  obtain ⟨ht,hj⟩ := (mem_layer s.r s.hp s.len (splitCuts_legal hx)).mp hx
  unfold freeParts
  split
  · rw [List.append_nil]
    exact volume_remaining F s.r ht hj whole
  · rename_i bad
    exact False.elim (bad (fits F hj))

end MSSC.Covering.Tier.Plan
