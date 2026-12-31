import MSSC.Multinomial

/-!
Finite type bounds for the mixed block permutation cover. Give the three
letters of a reference word integer weights equal to their counts. Among
types of the same length the reference type maximizes the total weight.
The first two counts determine the third, so the number of types costs at
most a square. Multiplying throughout avoids logarithms, rational rounding
and any need to omit letters whose counts are zero.
-/
namespace MSSC.Covering

private abbrev Letters := List (Fin 3)

def typeWeight (q x : List (Fin 3)) : Nat :=
  q.count 0 ^ x.count 0 * q.count 1 ^ x.count 1 * q.count 2 ^ x.count 2

private theorem self_pow_pos (n : Nat) : 0 < n ^ n := by
  cases n with
  | zero => decide
  | succ n => exact Nat.pow_pos (Nat.zero_lt_succ _)

theorem typeWeight_pos (q : List (Fin 3)) : 0 < typeWeight q q :=
  Nat.mul_pos (Nat.mul_pos (self_pow_pos _) (self_pow_pos _)) (self_pow_pos _)

private theorem fact_upper (a k : Nat) : fact (a+k) ≤ fact a * (a+k)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, fact, Nat.pow_succ]
    have lo := Nat.mul_le_mul_left (fact a) (Nat.pow_le_pow_left (Nat.le_succ (a+k)) k)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ih lo)) (Nat.le_of_eq (by ac_rfl))

private theorem fact_lower (a k : Nat) : fact a * a^k ≤ fact (a+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ a k, fact, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

/-- A one-letter comparison, including the case a = 0. -/
theorem fact_mode (a b : Nat) : fact a * a^b ≤ fact b * a^a := by
  rcases Nat.le_total a b with le|le
  · let k := b-a
    have eq : b = a+k := by unfold k; omega
    rw [eq, Nat.pow_add, Nat.mul_comm (a^a), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (fact_lower a k)
  · let k := a-b
    have eq : a = b+k := by unfold k; omega
    rw [eq, Nat.pow_add (b+k), Nat.mul_comm ((b+k)^b), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (fact_upper b k)

/-- A type has maximum mass at its own frequencies. -/
theorem type_mode (q x : List (Fin 3)) (len : x.length = q.length) :
    classCount x * typeWeight q x ≤ classCount q * typeWeight q q := by
  have product := Nat.mul_le_mul
    (Nat.mul_le_mul (fact_mode (q.count 0) (x.count 0)) (fact_mode (q.count 1) (x.count 1)))
    (fact_mode (q.count 2) (x.count 2))
  have bound : mult q * typeWeight q x ≤ mult x * typeWeight q q := by
    unfold mult typeWeight
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans product (Nat.le_of_eq (by ac_rfl)))
  have eq : classCount x * mult x = classCount q * mult q := by
    rw [classCount_mul, classCount_mul, len]
  apply Nat.le_of_mul_le_mul_right _ (mult_pos q)
  calc
    _ = classCount x * (mult q * typeWeight q x) := by ac_rfl
    _ ≤ classCount x * (mult x * typeWeight q q) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [← Nat.mul_assoc, eq]; ac_rfl

private def ternary : Nat → List Letters
  | 0 => [[]]
  | k+1 =>
    let xs := ternary k
    xs.map (List.cons 0) ++ xs.map (List.cons 1) ++ xs.map (List.cons 2)

private theorem mem_ternary (n : Nat) (x : Letters) :
    x ∈ ternary n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [ternary]
  | succ n ih =>
    cases x with
    | nil => simp [ternary]
    | cons a x =>
      have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases cases with rfl|rfl|rfl <;> simp [ternary, ih]

private theorem nodup_ternary (n : Nat) : (ternary n).Nodup := by
  induction n with
  | zero => simp [ternary]
  | succ n ih =>
    have head (a : Fin 3) : ((ternary n).map (List.cons a)).Nodup :=
      ih.map (List.cons a) (fun x y ne h => ne (List.cons.inj h).2)
    have diff {a b : Fin 3} (ne : a ≠ b) :
        ∀ x ∈ (ternary n).map (List.cons a),
          ∀ y ∈ (ternary n).map (List.cons b), x ≠ y := by
      intro x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1
    rw [ternary, List.nodup_append, List.nodup_append]
    refine ⟨⟨head 0,head 1,diff (by decide)⟩,head 2,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact diff (by decide : (0 : Fin 3) ≠ 2) x hx
    · exact diff (by decide : (1 : Fin 3) ≠ 2) x hx

private def mass (q : Letters) (xs : List Letters) : Nat :=
  (xs.map (typeWeight q)).sum

private theorem weight_cons (q : Letters) (a : Fin 3) (x : Letters) :
    typeWeight q (a :: x) = q.count a * typeWeight q x := by
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [typeWeight, Nat.pow_succ] <;> ac_rfl

private theorem mass_cons (q : Letters) (a : Fin 3) (xs : List Letters) :
    mass q (xs.map (List.cons a)) = q.count a * mass q xs := by
  unfold mass
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, weight_cons, ih, Nat.mul_add]

private theorem mass_append (q : Letters) (xs ys : List Letters) :
    mass q (xs ++ ys) = mass q xs + mass q ys := by
  simp [mass]

private theorem mass_all (q : Letters) (n : Nat) : mass q (ternary n) = q.length^n := by
  induction n with
  | zero => simp [ternary, mass, typeWeight]
  | succ n ih =>
    rw [ternary, mass_append, mass_append, mass_cons, mass_cons, mass_cons, ih,
      ← Nat.add_mul, ← Nat.add_mul, count_total, Nat.pow_succ']



private theorem split_mass (q : Letters) (xs : List Letters) (p : Letters → Bool) :
    mass q xs = mass q (xs.filter p) + mass q (xs.filter (fun x => !(p x))) := by
  unfold mass
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;>
      simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, ih] <;> omega

private theorem uniform_mass (q r : Letters) (xs : List Letters) (h : ∀ x ∈ xs, x.Perm r) :
    mass q xs = xs.length * typeWeight q r := by
  unfold mass
  have eq : xs.map (typeWeight q) = xs.map (Function.const _ (typeWeight q r)) := by
    apply List.map_congr_left
    intro x hx
    unfold Function.const typeWeight
    rw [(h x hx).count_eq, (h x hx).count_eq 1, (h x hx).count_eq 2]
  rw [eq, List.map_const, List.sum_replicate_nat]

/-- An arbitrary type contributes at most the weight of all words of its
length. This is valid even for zero weights on some letters. -/
theorem typeWeight_upper (q r : List (Fin 3)) :
    classCount r * typeWeight q r ≤ q.length ^ r.length := by
  let xs := ternary r.length
  let p := fun x : Letters => decide (x.Perm r)
  have perm (x : Letters) (hx : x ∈ xs.filter p) : x.Perm r :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have sub : typeWords r ⊆ xs.filter p := by
    intro x hx
    have pr := mem_typeWords.mp hx
    exact List.mem_filter.mpr ⟨(mem_ternary _ _).mpr pr.length_eq, decide_eq_true pr⟩
  have h := (nodup_typeWords r).length_le_of_subset sub
  rw [classCount_eq, ← mass_all]
  refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
  rw [← uniform_mass q r _ perm, split_mass q (ternary _) p]
  exact Nat.le_add_right _ _

private theorem mass_by (q : Letters) (xs : List Letters) (key : Letters → Nat) (k K : Nat)
    (range : ∀ x ∈ xs, key x < k)
    (fibers : ∀ i, i < k → mass q (xs.filter (fun x => decide (key x = i))) ≤ K) :
    mass q xs ≤ k * K := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [mass]
    | cons x xs => exact (Nat.not_lt_zero _ (range x List.mem_cons_self)).elim
  | succ k ih =>
    let p := fun x => decide (key x = k)
    let rest := xs.filter (fun x => !(p x))
    have hr : ∀ x ∈ rest, key x < k := by
      intro x hx
      obtain ⟨mem,ne⟩ := List.mem_filter.mp hx
      simp [p] at ne
      have := range x mem
      omega
    have hf (i : Nat) (hi : i < k) :
        mass q (rest.filter (fun x => decide (key x = i))) ≤ K := by
      have e : rest.filter (fun x => decide (key x = i)) =
          xs.filter (fun x => decide (key x = i)) := by
        unfold rest
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases h : key x = i
        · simp [h, p, Nat.ne_of_lt hi]
        · simp [h]
      rw [e]
      exact fibers i (by omega)
    rw [split_mass q xs p, Nat.succ_mul, Nat.add_comm (k*K)]
    exact Nat.add_le_add (fibers k (by omega)) (ih rest hr hf)

private theorem mass_bound (q : Letters) (xs : List Letters) (nodup : xs.Nodup)
    (len : ∀ x ∈ xs, x.length = q.length) :
    mass q xs ≤ (q.length+1)^2 * (classCount q * typeWeight q q) := by
  have finite (i : Fin 3) (x : Letters) (hx : x ∈ xs) : x.count i < q.length+1 := by
    rw [← len x hx]
    exact Nat.lt_succ_of_le List.count_le_length
  rw [show (q.length+1)^2 = (q.length+1) * (q.length+1) by rw [Nat.pow_two], Nat.mul_assoc]
  apply mass_by _ _ _ _ _ (finite 0)
  intro i _
  let p := fun x : Letters => decide (x.count 0 = i)
  apply mass_by _ _ (fun x => x.count 1) _ _
    (fun x hx => finite 1 x (List.mem_filter.mp hx).1)
  intro j _
  let t := fun x : Letters => decide (x.count 1 = j)
  let ys := (xs.filter p).filter t
  change mass q ys ≤ _
  have info (x : Letters) (hx : x ∈ ys) :
      x.length = q.length ∧ x.count 0 = i ∧ x.count 1 = j := by
    obtain ⟨hp,ht⟩ := List.mem_filter.mp hx
    obtain ⟨mem,hh⟩ := List.mem_filter.mp hp
    exact ⟨len x mem, of_decide_eq_true hh, of_decide_eq_true ht⟩
  by_cases empty : ys = []
  · simp [empty, mass]
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨size,a,b⟩ := info r hr
  have same (x : Letters) (hx : x ∈ ys) : x.Perm r := by
    obtain ⟨sx,ax,bx⟩ := info x hx
    apply List.perm_iff_count.mpr
    intro c
    have cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    have cx := count_total x
    have cr := count_total r
    rcases cases with rfl|rfl|rfl <;> omega
  have sub : ys ⊆ typeWords r := fun x hx => mem_typeWords.mpr (same x hx)
  have unique : ys.Nodup := (nodup.filter p).filter t
  have card := unique.length_le_of_subset sub
  rw [← classCount_eq] at card
  rw [uniform_mass _ _ _ same]
  exact Nat.le_trans (Nat.mul_le_mul_right _ card) (type_mode q r size)

/-- The lower estimate uses two independent counts per ternary type. -/
theorem typeWeight_lower (q : List (Fin 3)) :
    q.length ^ q.length ≤ (q.length+1)^2 * (classCount q * typeWeight q q) := by
  rw [← mass_all]
  exact mass_bound q _ (nodup_ternary _) (fun x hx => (mem_ternary _ x).mp hx)


theorem typeWeight_repeat (q r : List (Fin 3)) (b : Nat) :
    typeWeight q (List.replicate b r).flatten = (typeWeight q r)^b := by
  unfold typeWeight
  simp only [List.count_flatten, List.map_replicate, List.sum_replicate_nat]
  rw [Nat.pow_mul', Nat.pow_mul', Nat.pow_mul', Nat.mul_pow, Nat.mul_pow]

/-- A mixed region made of b copies of a single ternary histogram loses
at most two powers of the number of possible counts per block. This works
for empty blocks, absent colours and zero copies as well. -/
theorem classCount_repeat (q : List (Fin 3)) (b : Nat) :
    classCount (List.replicate b q).flatten ≤ ((q.length+1)^2 * classCount q)^b := by
  have upper := typeWeight_upper q (List.replicate b q).flatten
  rw [typeWeight_repeat, List.length_flatten, List.map_replicate,
    List.sum_replicate_nat, Nat.pow_mul'] at upper
  have lower := Nat.pow_le_pow_left (typeWeight_lower q) b
  rw [← Nat.mul_assoc, Nat.mul_pow _ (typeWeight q q)] at lower
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans upper lower) (Nat.pow_pos (typeWeight_pos q))

theorem classCount_repeat_cube (q : List (Fin 3)) (b : Nat) :
    classCount (List.replicate b q).flatten ≤ ((q.length+1)^3 * classCount q)^b :=
  Nat.le_trans (classCount_repeat q b)
    (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide))) b)

#guard classCount (List.replicate 3 [0,1,2]).flatten == 1680
#guard classCount (List.replicate 0 [0,1,2]).flatten == 1

end MSSC.Covering
