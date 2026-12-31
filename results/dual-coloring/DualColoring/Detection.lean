import Std

/-!
# Detection by independent edge tags

Fix every tag outside a chosen witness. In its remaining variables a
multilinear polynomial is recursively a constant or `x * a + b`.
A nonzero coefficient on the product of all remaining variables suffices.
The conditional counting argument uses two cancellation laws. The
last section derives the coefficient condition directly from a sparse
sum of tag monomials under the stated arithmetic laws.

The inequalities count complete lists of independent choices. All bounds
are exact inequalities of natural numbers, with no division or rounding.
-/

namespace DualColoring.Detection

universe u

variable {F : Type u}

/-- The next variable occurs only in the displayed linear factor. -/
inductive Multi (F : Type u) : Nat → Type u where
  | const (c : F) : Multi F 0
  | step {t : Nat} (a b : Multi F t) : Multi F (t+1)

/-- Coefficient of the product of all variables. -/
def Multi.full : {t : Nat} → Multi F t → F
  | _, .const c => c
  | _, .step a _ => a.full

/-- On lists of length t this uses exactly t inputs. -/
def Multi.eval [Zero F] [Mul F] [Add F] : {t : Nat} → Multi F t → List F → F
  | _, .const c, _ => c
  | _, .step a b, xs => xs.headD 0 * a.eval xs.tail + b.eval xs.tail

/-- Cartesian product, one independent draw per coordinate. -/
def assignments (values : List F) : Nat → List (List F)
  | 0 => [[]]
  | t+1 => (assignments values t).flatMap fun xs => values.map (· :: xs)

private theorem length_flat {α β : Type u} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ a, (f a).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem assignments_length (values : List F) (t : Nat) :
    (assignments values t).length = values.length ^ t := by
  induction t with
  | zero => simp [assignments]
  | succ t ih =>
    rw [assignments, length_flat _ (fun xs => values.map (· :: xs)) values.length
      (fun _ => List.length_map _), ih, Nat.pow_succ]

private theorem at_most_one_miss (p : F → Bool)
    (hu : ∀ x y, p x = false → p y = false → x = y)
    (values : List F) (hd : values.Nodup) :
    values.length - 1 ≤ values.countP p := by
  induction values with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
    have h := ih hxs
    rw [List.countP_cons, List.length_cons]
    cases hp : p x with
    | true => simp only [if_true]; omega
    | false =>
      have he : xs.countP p = xs.length := by
        apply List.countP_eq_length.mpr
        intro y hy
        cases hy' : p y with
        | true => rfl
        | false => exact False.elim (hx ((hu x y hp hy').symm ▸ hy))
      simp [he]

private theorem fiber_bound {α β : Type u} (l : List α) (f : α → List β)
    (p : α → Bool) (test : β → Bool) (m : Nat)
    (h : ∀ a, p a = true → m ≤ (f a).countP test) :
    l.countP p * m ≤ (l.flatMap f).countP test := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_cons, Nat.add_mul, Nat.add_comm]
    apply Nat.add_le_add _ ih
    split
    · rename_i ha
      simpa using h a ha
    · simp

section
variable [Zero F] [Mul F] [Add F] [DecidableEq F] {t : Nat}

/-- Finite product draws on which the polynomial evaluates to a nonzero value. -/
def hits (p : Multi F t) (values : List F) : Nat :=
  (assignments values t).countP fun xs => decide (p.eval xs ≠ 0)

/-- Exact lower bound on successful evaluations. The alphabet may be any
duplicate-free list of field elements. -/
theorem hits_lower
    (addCancel : ∀ x y z : F, x + z = y + z → x = y)
    (mulCancel : ∀ a : F, a ≠ 0 → ∀ x y : F, x * a = y * a → x = y)
    (values : List F) (hd : values.Nodup) (p : Multi F t) (hp : p.full ≠ 0) :
    (values.length - 1) ^ t ≤ hits p values := by
  induction p with
  | const c =>
    change c ≠ 0 at hp
    simp [hits, assignments, Multi.eval, hp]
  | @step t a b ih _ =>
    rw [Nat.pow_succ, hits, assignments]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (ih hp))
    unfold hits
    apply fiber_bound
    intro xs hx
    have ha : a.eval xs ≠ 0 := of_decide_eq_true hx
    rw [List.countP_map]
    apply at_most_one_miss _ _ _ hd
    intro x y hx' hy'
    have hx' : x * a.eval xs + b.eval xs = 0 := Classical.byContradiction (of_decide_eq_false hx')
    have hy' : y * a.eval xs + b.eval xs = 0 := Classical.byContradiction (of_decide_eq_false hy')
    exact mulCancel _ ha x y (addCancel _ _ _ (hx'.trans hy'.symm))

end

/-- Integer form of the complementary Bernoulli bound. -/
theorem scaled_bernoulli (q t : Nat) (hq : 0 < q) :
    q ^ t * q ≤ t * q ^ t + (q - 1) ^ t * q := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : (q-1)^t * q = (q-1)^t * (q-1) + (q-1)^t := by
      simpa only [show (q-1).succ = q by omega] using Nat.mul_succ ((q-1)^t) (q-1)
    have hl := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (Nat.sub_le q 1) t)
    have hi := Nat.mul_le_mul_right q ih
    rw [Nat.add_mul, hs, Nat.add_mul, Nat.mul_assoc t] at hi
    rw [Nat.pow_succ, Nat.pow_succ, Nat.succ_mul]
    omega

/-- The fraction of unsuccessful assignments is strictly below one in 128. -/
theorem small_miss {q t good : Nat} (large : 128 * t < q)
    (success : (q-1)^t ≤ good) :
    128 * (q^t - good) < q^t := by
  have hq : 0 < q := by omega
  have hs := scaled_bernoulli q t hq
  have hg := Nat.mul_le_mul_right q success
  have hl := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (n := t) hq)
  rw [Nat.mul_comm q _, Nat.mul_assoc 128] at hl
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  rw [Nat.mul_assoc 128, Nat.sub_mul]
  omega

/-- Draw the outside variables first, then all variables of the witness. -/
def trials (values : List F) (r t : Nat) : List (List F × List F) :=
  (assignments values r).flatMap fun ys => (assignments values t).map (ys, ·)

theorem trials_length (values : List F) (r t : Nat) :
    (trials values r t).length = values.length ^ (r+t) := by
  unfold trials
  rw [length_flat _ (fun ys => (assignments values t).map (ys, ·))
    (assignments values t).length (fun _ => List.length_map _),
    assignments_length, assignments_length, Nat.pow_add]

section
variable [Zero F] [Mul F] [Add F] [DecidableEq F] {t : Nat}

def successes (values : List F) (r : Nat) (p : List F → Multi F t) : Nat :=
  (trials values r t).countP fun pair => decide ((p pair.1).eval pair.2 ≠ 0)

/-- Outside assignments can affect every coefficient except that the
coefficient of the entire witness must stay nonzero. -/
theorem successes_lower
    (addCancel : ∀ x y z : F, x + z = y + z → x = y)
    (mulCancel : ∀ a : F, a ≠ 0 → ∀ x y : F, x * a = y * a → x = y)
    (values : List F) (hd : values.Nodup) (r : Nat)
    (p : List F → Multi F t) (hp : ∀ ys, (p ys).full ≠ 0) :
    values.length ^ r * (values.length - 1) ^ t ≤ successes values r p := by
  have hc : (assignments values r).countP (fun _ => true) = values.length ^ r := by
    rw [List.countP_eq_length.mpr (by intros; rfl), assignments_length]
  rw [← hc]
  unfold successes trials
  apply fiber_bound
  intro ys _
  rw [List.countP_map]
  exact hits_lower addCancel mulCancel values hd (p ys) (hp ys)

/-- The one-sided miss estimate in the theorem, including the independent
draws outside the selected witness. The left side is 128 times the exact
number of failing assignments. -/
theorem miss_bound
    (addCancel : ∀ x y z : F, x + z = y + z → x = y)
    (mulCancel : ∀ a : F, a ≠ 0 → ∀ x y : F, x * a = y * a → x = y)
    (values : List F) (hd : values.Nodup) (r : Nat)
    (p : List F → Multi F t) (hp : ∀ ys, (p ys).full ≠ 0)
    (n : Nat) (ht : t ≤ n) (size : 128 * (n+1) ≤ values.length) :
    128 * (values.length ^ (r+t) - successes values r p) < values.length ^ (r+t) := by
  have h := successes_lower addCancel mulCancel values hd r p hp
  have hq : 128 * t < values.length := by omega
  have hpos : 0 < values.length ^ r := Nat.pow_pos (by omega)
  have hs := small_miss hq (Nat.le_refl _)
  have hb := Nat.mul_lt_mul_of_pos_left hs hpos
  rw [Nat.mul_left_comm, Nat.mul_sub] at hb
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)) hb

/-- If every conditioned evaluation vanishes, no trial can accept. -/
theorem no_hit_of_zero (values : List F) (r : Nat) (p : List F → Multi F t)
    (h : ∀ ys xs, (p ys).eval xs = 0) : successes values r p = 0 := by
  apply List.countP_eq_zero.mpr
  intro pair _
  simp [h]

end

/-! ## From tag supports to the conditioned polynomial -/

universe v
variable {E : Type v}

/-- A coefficient and the tag names that occur once in its monomial. -/
structure Term (F : Type u) (E : Type v) where
  coeff : F
  support : List E

/-- Field laws used to regroup terms and apply the counting argument. -/
structure Laws (F : Type u) [Zero F] [Add F] [Mul F] : Prop where
  add_zero : ∀ x : F, x + 0 = x
  add_assoc : ∀ x y z : F, (x + y) + z = x + (y + z)
  add_left_comm : ∀ x y z : F, x + (y + z) = y + (x + z)
  mul_add : ∀ x y z : F, x * (y + z) = x * y + x * z
  mul_zero : ∀ x : F, x * 0 = 0
  add_cancel : ∀ x y z : F, x + z = y + z → x = y
  mul_cancel : ∀ a : F, a ≠ 0 → ∀ x y : F, x * a = y * a → x = y

private theorem perm_of_cover [DecidableEq E] {a b : List E} (hd : a.Nodup)
    (h : a ⊆ b) (hl : b.length ≤ a.length) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    have he : b = [] := by simpa using hl
    rw [he]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.cons_subset.mp h
    obtain ⟨hne, hd'⟩ := List.nodup_cons.mp hd
    have hs' : xs ⊆ b.erase x := by
      intro y hy
      have hyx : y ≠ x := fun e => hne (e ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hs hy)
    have hl' : (b.erase x).length ≤ xs.length := by
      rw [List.length_erase_of_mem hx]
      rw [List.length_cons] at hl
      omega
    exact (List.Perm.cons x (ih hd' hs' hl')).trans (List.perm_cons_erase hx).symm

section
variable [Zero F] [Mul F] [Add F] [DecidableEq E]

/-- Scale a coefficient by the product of the listed tags in its support. -/
def scale (s : List E) (c : F) : List E → List F → F
  | [], _ => c
  | e :: es, xs =>
    if e ∈ s then xs.headD 0 * scale s c es xs.tail else scale s c es xs.tail

def total (f : Term F E → F) : List (Term F E) → F
  | [] => 0
  | z :: zs => f z + total f zs

/-- The original sum of products. Each edge appears in the list of witness
names or in the list of outside names. -/
def sparseEval (terms : List (Term F E)) (chosen outside : List E) (xs ys : List F) : F :=
  total (fun z => scale z.support (scale z.support z.coeff outside ys) chosen xs) terms

/-- Specialize outside variables and split on successive witness variables. -/
def specialize (outside : List E) (ys : List F) :
    (chosen : List E) → List (Term F E) → Multi F chosen.length
  | [], terms => .const (total (fun z => scale z.support z.coeff outside ys) terms)
  | e :: es, terms =>
    .step (specialize outside ys es (terms.filter fun z => decide (e ∈ z.support)))
          (specialize outside ys es (terms.filter fun z => decide (e ∉ z.support)))

private theorem split_sum (law : Laws F) (e : E) (x : F) (f : Term F E → F)
    (terms : List (Term F E)) :
    x * total f (terms.filter fun z => decide (e ∈ z.support)) +
      total f (terms.filter fun z => decide (e ∉ z.support)) =
    total (fun z => if e ∈ z.support then x * f z else f z) terms := by
  induction terms with
  | nil => simp [total, law.mul_zero, law.add_zero]
  | cons z zs ih =>
    by_cases he : e ∈ z.support
    · simp only [List.filter_cons, decide_eq_true_eq, he, if_true, not_true, if_false, total]
      rw [law.mul_add, law.add_assoc, ih]
    · simp only [List.filter_cons, decide_eq_true_eq, he, not_false_eq_true, if_true, if_false, total]
      rw [law.add_left_comm, ih]

theorem eval_specialize (law : Laws F) (terms : List (Term F E)) (chosen outside : List E)
    (xs ys : List F) :
    (specialize outside ys chosen terms).eval xs = sparseEval terms chosen outside xs ys := by
  induction chosen generalizing terms xs with
  | nil => simp [specialize, Multi.eval, sparseEval, scale]
  | cons e es ih =>
    rw [specialize, Multi.eval, ih, ih]
    unfold sparseEval
    rw [split_sum law]
    simp only [scale]

theorem full_specialize (terms : List (Term F E)) (chosen outside : List E)
    (ys : List F) :
    (specialize outside ys chosen terms).full =
      total (fun z => scale z.support z.coeff outside ys)
        (terms.filter fun z => decide (chosen ⊆ z.support)) := by
  induction chosen generalizing terms with
  | nil =>
    have he : (terms.filter fun z => decide ([] ⊆ z.support)) = terms :=
      List.filter_eq_self.mpr fun z _ => decide_eq_true (List.nil_subset z.support)
    rw [specialize, Multi.full, he]
  | cons e es ih =>
    rw [specialize, Multi.full, ih, List.filter_filter]
    apply congrArg
    apply List.filter_congr
    intro z _
    simp [List.cons_subset, and_comm]

omit [Zero F] [Mul F] [Add F] in
private theorem filter_empty (w : Term F E) (hd : w.support.Nodup)
    (rest : List (Term F E))
    (h : ∀ z ∈ rest, z.support.length ≤ w.support.length ∧ ¬ w.support.Perm z.support) :
    (rest.filter fun z => decide (w.support ⊆ z.support)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro z hz ht
  exact (h z hz).2 (perm_of_cover hd (of_decide_eq_true ht) (h z hz).1)

omit [Add F] in
private theorem unscaled (s : List E) (c : F) (outside : List E) (ys : List F)
    (hout : ∀ e ∈ outside, e ∉ s) : scale s c outside ys = c := by
  induction outside generalizing ys with
  | nil => rfl
  | cons e es ih =>
    have he := hout e (by simp)
    rw [scale, if_neg he]
    exact ih _ fun x hx => hout x (by simp [hx])

/-- A term of maximal degree survives conditioning unchanged when its
support has no repetitions and differs as a set from every competing
support of that degree. The term can occur anywhere in the sum. -/
theorem full_of_witness (law : Laws F) (w : Term F E) (hd : w.support.Nodup)
    (before after : List (Term F E))
    (h : ∀ z ∈ before ++ after, z.support.length ≤ w.support.length ∧
      ¬ w.support.Perm z.support)
    (outside : List E) (hout : ∀ e ∈ outside, e ∉ w.support) (ys : List F) :
    (specialize outside ys w.support (before ++ w :: after)).full = w.coeff := by
  have hleft := filter_empty w hd before (fun z hz => h z (List.mem_append_left _ hz))
  have hright := filter_empty w hd after (fun z hz => h z (List.mem_append_right _ hz))
  rw [full_specialize, List.filter_append, hleft, List.filter_cons,
    if_pos (decide_eq_true (List.Subset.refl _)), hright, List.nil_append,
    total, total, law.add_zero, unscaled _ _ _ _ hout]

/-- Direct hit count for a given sum of tag monomials. Both lists of
arguments are sampled independently. -/
def sparseHits [DecidableEq F] (values : List F) (terms : List (Term F E))
    (chosen outside : List E) : Nat :=
  (trials values outside.length chosen.length).countP fun pair =>
    decide (sparseEval terms chosen outside pair.2 pair.1 ≠ 0)

/-- An empty sum of witnesses never passes the evaluation test. -/
theorem sparseHits_nil [DecidableEq F] (values : List F) (chosen outside : List E) :
    sparseHits values [] chosen outside = 0 := by
  apply List.countP_eq_zero.mpr
  intro pair _
  simp [sparseEval, total]

theorem sparseHits_eq [DecidableEq F] (law : Laws F) (values : List F)
    (terms : List (Term F E)) (chosen outside : List E) :
    sparseHits values terms chosen outside =
      successes values outside.length (fun ys => specialize outside ys chosen terms) := by
  simp only [sparseHits, successes, eval_specialize law]

/-- Detection directly for a sum with a unique maximal-degree witness
support. Competing terms of the same degree are allowed. When the tag
names are enumerated once in witness and outside lists, the sample
space is exactly the independent tag assignments. -/
theorem sparse_miss_bound [DecidableEq F] (law : Laws F) (values : List F)
    (distinct : values.Nodup) (w : Term F E) (hw : w.coeff ≠ 0) (hd : w.support.Nodup)
    (before after : List (Term F E))
    (h : ∀ z ∈ before ++ after, z.support.length ≤ w.support.length ∧
      ¬ w.support.Perm z.support)
    (outside : List E) (hout : ∀ e ∈ outside, e ∉ w.support)
    (n : Nat) (ht : w.support.length ≤ n) (size : 128 * (n+1) ≤ values.length) :
    128 * (values.length ^ (outside.length + w.support.length) -
      sparseHits values (before ++ w :: after) w.support outside) <
    values.length ^ (outside.length + w.support.length) := by
  rw [sparseHits_eq law]
  apply miss_bound law.add_cancel law.mul_cancel values distinct _ _ _ n ht size
  intro ys
  rw [full_of_witness law w hd before after h outside hout ys]
  exact hw

end

end DualColoring.Detection
