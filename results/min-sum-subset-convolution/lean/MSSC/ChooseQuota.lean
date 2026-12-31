import MSSC.ChooseLabels

/-! Translate Hamming weights prescribed on the final mask into
independent quotas on the free coordinates. If the base already
exceeds any prescribed weight, an extra empty slice of quota one
makes the enumeration empty. -/
namespace MSSC.Covering.Quota

variable {n : Nat} {ps : List (Part n)} {A B : Index n} {F : Fin n → Bool}

def Part.remaining (A : Index n) (F : Fin n → Bool) (p : Part n) : Part n :=
  ⟨p.positions.filter F, p.quota - p.positions.countP (bitsOf A)⟩

def freeParts (A : Index n) (F : Fin n → Bool) (ps : List (Part n)) : List (Part n) :=
  ps.map (Part.remaining A F) ++
    if ps.all (fun p => decide (p.positions.countP (bitsOf A) ≤ p.quota)) then []
    else [⟨[],1⟩]

theorem freeParts_coordinates (A : Index n) (F : Fin n → Bool) (ps : List (Part n)) :
    coordinates (freeParts A F ps) = (coordinates ps).filter F := by
  rw [freeParts,coordinates,List.flatMap_append,List.flatMap_map,coordinates,List.filter_flatMap]
  split <;> simp [Part.remaining]

theorem freeParts_nodup (A : Index n) (F : Fin n → Bool) (nd : (coordinates ps).Nodup) :
    (coordinates (freeParts A F ps)).Nodup := by
  rw [freeParts_coordinates]
  exact List.filter_sublist.nodup nd

theorem freeParts_subset (A : Index n) (F : Fin n → Bool) (ps : List (Part n)) :
    ∀ i ∈ coordinates (freeParts A F ps), F i = true := by
  rw [freeParts_coordinates]
  exact fun _ hi => (List.mem_filter.mp hi).2

theorem freeParts_length (A : Index n) (F : Fin n → Bool) (ps : List (Part n)) :
    (freeParts A F ps).length ≤ ps.length + 1 := by
  rw [freeParts,List.length_append,List.length_map]
  split <;> simp

theorem freeParts_quota (A : Index n) (F : Fin n → Bool)
    (bound : ∀ p ∈ ps, p.quota ≤ n + 1) : ∀ p ∈ freeParts A F ps, p.quota ≤ n + 1 := by
  rw [freeParts,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun p hp => Nat.le_trans (Nat.sub_le ..) (bound p hp),?_⟩
  split <;> simp

theorem freeParts_clear {side : Bool} (ps : List (Part n))
    (off : ∀ i, F i = true → bitsOf A i = false)
    (second : side = true → ∀ i, F i = true → bitsOf B i = false) :
    Clear side A B (freeParts A F ps) := by
  intro i hi
  have hf := freeParts_subset A F ps i hi
  exact ⟨off i hf,fun s => second s i hf⟩

private theorem check_freeParts (A : Index n) (F f : Fin n → Bool) (ps : List (Part n)) :
    (∀ p ∈ freeParts A F ps, p.positions.countP f = p.quota) ↔
      ∀ p ∈ ps, p.positions.countP (bitsOf A) + (p.positions.filter F).countP f = p.quota := by
  rw [freeParts,List.forall_mem_append,List.forall_mem_map]
  split
  next fits =>
    simp only [List.all_eq_true,decide_eq_true_eq] at fits
    simp only [Part.remaining,List.not_mem_nil,false_implies,implies_true,and_true]
    constructor
    · intro h p hp
      rw [h p hp,Nat.add_sub_of_le (fits p hp)]
    · intro h p hp
      exact (Nat.eq_sub_of_add_eq' (h p hp))
  next fails =>
    simp only [List.all_eq_true,decide_eq_true_eq] at fails
    constructor
    · rintro ⟨_,bad⟩
      have eq : 0 = 1 := bad _ List.mem_cons_self
      contradiction
    · intro h
      exact False.elim (fails (fun p hp => Nat.le.intro (h p hp)))

theorem countP_move (off : ∀ i, F i = true → bitsOf A i = false) {x : Index n}
    (sub : ∀ i, bitsOf x i = true → F i = true) (is : List (Fin n)) :
    is.countP (fun i => bitsOf A i || bitsOf x i) =
      is.countP (bitsOf A) + (is.filter F).countP (bitsOf x) := by
  rw [List.countP_filter]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.countP_cons,ih]
    cases e : bitsOf x i with
    | false => simp [Nat.add_right_comm]
    | true => simp [off i (sub i e),sub i e,Nat.add_assoc]

theorem realizes_freeParts (cover : ∀ i, F i = true → i ∈ coordinates ps)
    (off : ∀ i, F i = true → bitsOf A i = false) (x : Index n) :
    Realizes (freeParts A F ps) x ↔ (∀ i, bitsOf x i = true → F i = true) ∧
      ∀ p ∈ ps, p.positions.countP (fun i => bitsOf A i || bitsOf x i) = p.quota := by
  rw [Realizes,freeParts_coordinates,check_freeParts]
  constructor
  · rintro ⟨all,counts⟩
    have sub (i : Fin n) (hi : bitsOf x i = true) := (List.mem_filter.mp (all i hi)).2
    exact ⟨sub,fun p hp => (countP_move off sub _).trans (counts p hp)⟩
  · rintro ⟨sub,counts⟩
    exact ⟨fun i hi => List.mem_filter.mpr ⟨cover i (sub i hi),sub i hi⟩,
      fun p hp => (countP_move off sub _).symm.trans (counts p hp)⟩

open RAM.Flow

theorem freeParts_need (A : Index n) (F : Fin n → Bool)
    (bound : ∀ p ∈ ps, p.quota ≤ n + 1) :
    ∀ p ∈ (freeParts A F ps).map Part.piece, p.need ≤ n + 1 := by
  rw [List.forall_mem_map]
  exact freeParts_quota A F bound

theorem freeParts_cells (A : Index n) (F : Fin n → Bool) (nd : (coordinates ps).Nodup) :
    QuotaK.cells ((freeParts A F ps).map Part.piece) ≤ 3*(ps.length+1) + n := by
  rw [QuotaK.cells,List.length_map]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (freeParts_length A F ps))
    (parts_width_le (freeParts_nodup A F nd))

theorem freeParts_price (A : Index n) (F : Fin n → Bool) (nd : (coordinates ps).Nodup) :
    QuotaK.price ((freeParts A F ps).map Part.piece) ≤ 16*n + 14*(ps.length+1) + 1 := by
  rw [QuotaK.price,List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (parts_width_le (freeParts_nodup A F nd)))
    (Nat.mul_le_mul_left _ (freeParts_length A F ps))) 1

end MSSC.Covering.Quota
