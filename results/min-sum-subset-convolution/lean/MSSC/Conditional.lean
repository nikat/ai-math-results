import MSSC.Shuffles
import MSSC.GreedyCover

/-!
Choose a labelled permutation by conditional expectation, using integer
numbers of successful completions. Only the next slot is tried at each
iteration. No list of complete shuffles is constructed by the selector.
-/
namespace MSSC.Covering
variable {α ι : Type}

private def prefixWeight (xs : List α) (W : List ι → α → Nat) (pre : List ι) : Nat :=
  (xs.map (W pre)).sum

private def nextPick (xs : List α) (W : List ι → α → Nat)
    (pre : List ι) (a : ι) (as : List ι) : ι × List ι :=
  firstMax (fun p => prefixWeight xs W (pre ++ [p.1])) (a,as)
    ((picks as).map (fun p : ι × List ι => (p.1,a :: p.2)))

private theorem nextPick_spec (xs : List α) (W : List ι → α → Nat)
    (pre : List ι) (a : ι) (as : List ι) :
    let q := nextPick xs W pre a as
    (a :: as).Perm (q.1 :: q.2) ∧ ∀ b ∈ a :: as,
      prefixWeight xs W (pre ++ [b]) ≤ prefixWeight xs W (pre ++ [q.1]) := by
  let q := nextPick xs W pre a as
  have top : q ∈ picks (a :: as) ∧
      ∀ p ∈ picks (a :: as),
        prefixWeight xs W (pre ++ [p.1]) ≤ prefixWeight xs W (pre ++ [q.1]) :=
    firstMax_spec (fun p : ι × List ι => prefixWeight xs W (pre ++ [p.1]))
      (a,as) ((picks as).map (fun p : ι × List ι => (p.1,a :: p.2)))
  refine ⟨picks_perm top.1, ?_⟩
  intro b hb
  rw [← picks_fst (a :: as)] at hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  exact top.2 p hp

private def selectAux (xs : List α) (W : List ι → α → Nat)
    (pre : List ι) : Nat → List ι → List ι
  | 0, rem => pre ++ rem
  | _ + 1, [] => pre
  | k + 1, a :: as =>
    let q := nextPick xs W pre a as
    selectAux xs W (pre ++ [q.1]) k q.2

/-- Greedy extension, breaking ties by the original order of unassigned
slots. W supplies the completion count for one item at a given prefix. -/
def selectOrder (xs : List α) (slots : List ι) (W : List ι → α → Nat) : List ι :=
  selectAux xs W [] slots.length slots

private theorem selectAux_perm (xs : List α) (W : List ι → α → Nat)
    (pre rem : List ι) (k : Nat) : (pre ++ rem).Perm (selectAux xs W pre k rem) := by
  induction k generalizing pre rem with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases rem with
    | nil => simp [selectAux]
    | cons a as =>
      let q := nextPick xs W pre a as
      have pos : (pre ++ a :: as).Perm ((pre ++ [q.1]) ++ q.2) := by
        rw [List.append_assoc, List.singleton_append]
        exact (List.Perm.refl pre).append (nextPick_spec xs W pre a as).1
      exact pos.trans (ih _ _)

theorem selectOrder_perm (xs : List α) (slots : List ι) (W : List ι → α → Nat) :
    slots.Perm (selectOrder xs slots W) := selectAux_perm xs W [] slots slots.length

private theorem sumRows (xs : List α) (rem : List ι) (f : ι → α → Nat) :
    (xs.map fun x => (rem.map fun a => f a x).sum).sum =
      (rem.map fun a => (xs.map (f a)).sum).sum := by
  induction xs with
  | nil =>
    induction rem with
    | nil => rfl
    | cons a rem ih => simpa using ih
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction rem with
    | nil => rfl
    | cons a rem ih =>
      simp only [List.map_cons, List.sum_cons] at *
      omega

private theorem sum_cap (rem : List ι) (f : ι → Nat) (M : Nat) (h : ∀ a ∈ rem, f a ≤ M) :
    (rem.map f).sum ≤ rem.length * M := by
  induction rem with
  | nil => simp
  | cons a rem ih =>
    have ha := h a List.mem_cons_self
    have rest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem one_step (xs : List α) (W : List ι → α → Nat)
    (pre : List ι) (a : ι) (as : List ι)
    (h : ∀ x ∈ xs, ((a :: as).map (fun b => W (pre ++ [b]) x)).sum = W pre x) :
    prefixWeight xs W pre ≤ (a :: as).length *
      prefixWeight xs W (pre ++ [(nextPick xs W pre a as).1]) := by
  have eq : xs.map (W pre) =
      xs.map (fun x => ((a :: as).map (fun b => W (pre ++ [b]) x)).sum) :=
    List.map_inj_left.mpr (fun x hx => (h x hx).symm)
  unfold prefixWeight
  rw [eq, sumRows xs (a :: as) (fun b x => W (pre ++ [b]) x)]
  exact sum_cap _ _ _ (nextPick_spec xs W pre a as).2

private theorem selectAux_bound (xs : List α) (slots : List ι) (W : List ι → α → Nat)
    (h : ∀ x ∈ xs, ∀ pre rem : List ι, slots.Perm (pre ++ rem) → rem ≠ [] →
      (rem.map (fun a => W (pre ++ [a]) x)).sum = W pre x)
    (k : Nat) (pre rem : List ι) (perm : slots.Perm (pre ++ rem)) (len : rem.length = k) :
    prefixWeight xs W pre ≤ fact k * prefixWeight xs W (selectAux xs W pre k rem) := by
  induction k generalizing pre rem with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    simp [fact, selectAux]
  | succ k ih =>
    cases rem with
    | nil => contradiction
    | cons a as =>
      let q := nextPick xs W pre a as
      have good : (a :: as).Perm (q.1 :: q.2) := (nextPick_spec xs W pre a as).1
      have pos : slots.Perm ((pre ++ [q.1]) ++ q.2) := by
        rw [List.append_assoc, List.singleton_append]
        exact perm.trans ((List.Perm.refl pre).append good)
      have len' := good.length_eq
      rw [len, List.length_cons] at len'
      have tail := ih _ _ pos (Nat.succ.inj len'.symm)
      have first := one_step xs W pre a as (fun x hx => h x hx _ _ perm (by simp))
      rw [len] at first
      rw [fact, Nat.mul_assoc]
      exact Nat.le_trans first (Nat.mul_le_mul_left _ tail)

/-- The chosen permutation covers at least its uniform expectation if
terminal weights are indicator functions. This inequality also applies
to arbitrary additive natural completion weights. -/
theorem selectOrder_bound (xs : List α) (slots : List ι) (W : List ι → α → Nat)
    (h : ∀ x ∈ xs, ∀ pre rem : List ι, slots.Perm (pre ++ rem) → rem ≠ [] →
      (rem.map (fun a => W (pre ++ [a]) x)).sum = W pre x) :
    (xs.map (W [])).sum ≤ fact slots.length * (xs.map (W (selectOrder xs slots W))).sum :=
  selectAux_bound xs slots W h slots.length [] slots (List.Perm.refl _) rfl

private theorem root_sum (ys : List α) (f : α → Nat) (den L : Nat)
    (h : ∀ x ∈ ys, L ≤ den * f x) :
    L * ys.length ≤ den * (ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

private theorem leaf_sum (ys : List α) (f : α → Nat) (p : α → Bool)
    (h : ∀ x ∈ ys, f x = if p x then 1 else 0) :
    (ys.map f).sum = (ys.filter p).length := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    cases e : p a <;> simp [e,Nat.add_comm]

/-- Bridge from completion counts to the iterative cover theorem. The
hypotheses concern a single item at a time. They are inherited by every
sublist of items that has not yet been covered. -/
theorem selectOrder_removes (xs : List α) (slots : List ι) (W : List ι → α → Nat)
    (hits : List ι → α → Bool) (den num : Nat)
    (h : ∀ x ∈ xs, ∀ pre rem : List ι, slots.Perm (pre ++ rem) → rem ≠ [] →
      (rem.map (fun a => W (pre ++ [a]) x)).sum = W pre x)
    (root : ∀ x ∈ xs, num * fact slots.length ≤ den * W [] x)
    (leaf : ∀ x ∈ xs, ∀ order, slots.Perm order →
      W order x = if hits order x then 1 else 0) :
    Removes xs (fun ys => selectOrder ys slots W) hits den num := by
  intro ys sub _
  have step := selectOrder_bound ys slots W (fun x hx => h x (sub x hx))
  have fin := leaf_sum ys (W (selectOrder ys slots W)) (hits (selectOrder ys slots W))
    (fun x hx => leaf x (sub x hx) _ (selectOrder_perm ys slots W))
  rw [fin] at step
  have start := root_sum ys (W []) den (num * fact slots.length)
    (fun x hx => root x (sub x hx))
  have bound := Nat.le_trans start (Nat.mul_le_mul_left den step)
  rw [Nat.mul_comm num (fact _), Nat.mul_assoc (fact _), Nat.mul_left_comm den] at bound
  exact Nat.le_of_mul_le_mul_left bound (fact_pos _)

-- The first coordinate with maximal weight is chosen first. Unconstrained
-- later coordinates retain their original relative order.
#guard selectOrder [1,0,1] [2,1,0]
  (fun pre x => if pre.head? == some x then 1 else 0) == [1,2,0]

end MSSC.Covering
