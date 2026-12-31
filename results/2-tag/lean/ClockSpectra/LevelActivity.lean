import ClockSpectra.Model

/-! The parity of the flips on each tree level is a character.
Prescribing every action on k levels therefore needs at least k symbols. -/
namespace ClockSpectra.LevelActivity
variable {α : Type}

private def level : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | j+1, f => level j (fun p => f (false::p)) ^^ level j (fun p => f (true::p))

private def signature (P : Table α) (w : List α) : Mask :=
  fun j => level j (fun p => parity (run P w p))

private theorem join (P : Table α) (u v : List α) :
    signature P (u++v) = add (signature P u) (signature P v) := by
  funext j
  induction j generalizing u v with
  | zero => exact parity_append u v
  | succ j ih =>
    have eq (w : List α) : signature P w (j+1) =
        (signature P (sweep P false w) j ^^ signature P (sweep P true w) j) := rfl
    simp only [add,eq,sweep_append,ih]
    cases parity u <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ d) ^^ (c ^^ b)) =
        ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

private def sums (P : Table α) : List α → List Mask
  | [] => [signature P []]
  | i::s => sums P s ++ (sums P s).map (add (signature P [i]))

private theorem closed (P : Table α) (s : List α) {i} (hi : i ∈ s) {u} (hu : u ∈ sums P s) :
    add (signature P [i]) u ∈ sums P s := by
  induction s generalizing u with
  | nil => contradiction
  | cons j s ih =>
    rw [sums,List.mem_append] at hu ⊢
    rw [List.mem_cons] at hi
    rcases hu with h | h
    · rcases hi with rfl | h'
      · exact .inr (List.mem_map.mpr ⟨_,h,rfl⟩)
      · exact .inl (ih h' h)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      rcases hi with rfl | h'
      · have cancel (a b : Mask) : add a (add a b) = b := by
          funext k; simp [add]
        left; rwa [cancel]
      · right; refine List.mem_map.mpr ⟨_,ih h' hv,?_⟩
        funext k; simp [add,Bool.xor_left_comm]

private theorem size (k : Nat) (s : List Mask)
    (h : ∀ m : Mask, ∃ v ∈ s, ∀ j < k, v j = m j) : 2^k ≤ s.length := by
  induction k generalizing s with
  | zero =>
    obtain ⟨v,hv,_⟩ := h zero
    exact List.length_pos_of_mem hv
  | succ k ih =>
    have count (b : Bool) : 2^k ≤ (s.filter fun v => v 0 == b).length := by
      rw [← List.length_map (f := shift)]
      apply ih
      intro m
      obtain ⟨v,hv,e⟩ := h (prepend b m)
      refine ⟨_,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr (e 0 (by omega))⟩,rfl⟩,
        fun j hj => e (j+1) (by omega)⟩
    have total (l : List Mask) :
        (l.filter fun v => v 0 == false).length + (l.filter fun v => v 0 == true).length =
          l.length := by
      induction l with
      | nil => rfl
      | cons v l ih => cases e : v 0 <;> simp [e] at ih ⊢ <;> omega
    have := count false
    have := count true
    have := total s
    rw [Nat.pow_succ]; omega

/-- The lower bound holds even if boundedness is dropped. -/
theorem alphabet_bound (P : Table α) (s : List α) (cover : ∀ i, i ∈ s) (k : Nat)
    (full : ∀ f : List Bool → Bool, ∃ w, ∀ p, p.length < k → parity (run P w p) = f p) :
    k ≤ s.length := by
  have member (w : List α) : signature P w ∈ sums P s := by
    induction w with
    | nil =>
      suffices ∀ l, signature P [] ∈ sums P l from this s
      intro l; induction l with
      | nil => simp [sums]
      | cons i l ih => exact List.mem_append_left _ ih
    | cons i w ih =>
      rw [show i::w = [i]++w from rfl,join]
      exact closed P s (cover i) ih
  have len (l : List α) : (sums P l).length = 2^l.length := by
    induction l <;> simp [sums, *,Nat.pow_succ,Nat.mul_two]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← len]
  apply size
  intro m
  obtain ⟨w,h⟩ := full fun p => (!p.contains true) && m p.length
  refine ⟨_,member w,fun j hj => ?_⟩
  suffices aux : ∀ (g : List Bool → Bool) (u : Mask),
      (∀ p, p.length = j → g p = ((!p.contains true) && u j)) → level j g = u j from
    aux _ m fun p hp => by rw [h p (by omega),hp]
  clear h hj
  induction j with
  | zero => intro g u hg; exact hg [] rfl
  | succ j ih =>
    intro g u hg
    rw [level,ih _ (shift u),ih _ zero]
    · simp [shift,zero]
    · intro p hp; rw [hg _ (by simp [hp])]; simp [zero]
    · intro p hp; rw [hg _ (by simp [hp])]; simp [shift]

end ClockSpectra.LevelActivity
