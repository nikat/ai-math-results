import MSSC.KronRun

/-!
Width of scalar values during the slice implementation of the Kronecker
transform. A bound applies recursively to all children and to every
sublist of each dot product at the current node. This includes the zero
accumulator, individual products and the final stored values. Operation
counts and addresses are separate from these signed data values.
-/
namespace MSSC.Kron

variable {p q n w : Nat}

/-- The summand used by inner at a given output of a non-leaf call. -/
def gatherTerm (M : Matrix p q) (n : Nat) (v : Grid p (n+1))
    (y : Word q (n+1)) (a : Fin p) : Int :=
  let slices : Vector (Grid p n) p := v
  let cache := Vector.ofFn fun i : Fin p => run M n slices[i.val]
  read q n cache[a.val].1 (fun j => y j.castSucc) * M (y (Fin.last n)) a

theorem gather_sum (M : Matrix p q) (n : Nat) (v : Grid p (n+1)) (y : Word q (n+1)) :
    (List.ofFn (gatherTerm M n v y)).sum = read q (n+1) (run M (n+1) v).1 y := by
  rw [run]
  dsimp only
  rw [read_fill]
  rfl

def Safe (M : Matrix p q) (w : Nat) : (n : Nat) → Grid p n → Prop
  | 0, v => (show Int from v).natAbs ≤ 2^w
  | n+1, v =>
    let slices : Vector (Grid p n) p := v
    (∀ a : Fin p, Safe M w n slices[a.val]) ∧
    ∀ (y : Word q (n+1)) (xs : List Int),
      xs.Sublist (List.ofFn (gatherTerm M n v y)) → xs.sum.natAbs ≤ 2^w

variable {M : Matrix p q}

theorem Safe.mono {v : Grid p n} {w' : Nat} (h : Safe M w n v) (le : w ≤ w') :
    Safe M w' n v := by
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) le
  induction n with
  | zero => rw [Safe] at h ⊢; exact Nat.le_trans h grow
  | succ n ih =>
    rw [Safe] at h ⊢
    exact ⟨fun a => ih (h.1 a), fun y xs sub => Nat.le_trans (h.2 y xs sub) grow⟩

theorem Safe.child {v : Grid p (n+1)} (h : Safe M w (n+1) v) (a : Fin p) :
    Safe M w n (show Vector (Grid p n) p from v)[a.val] := by
  rw [Safe] at h
  exact h.1 a

theorem Safe.accumulator {v : Grid p (n+1)} (h : Safe M w (n+1) v)
    (y : Word q (n+1)) {xs : List Int} (sub : xs.Sublist (List.ofFn (gatherTerm M n v y))) :
    xs.sum.natAbs ≤ 2^w := by
  rw [Safe] at h
  exact h.2 y xs sub

theorem Safe.prefix {v : Grid p (n+1)} (h : Safe M w (n+1) v)
    (y : Word q (n+1)) (i : Nat) :
    ((List.ofFn (gatherTerm M n v y)).take i).sum.natAbs ≤ 2^w :=
  h.accumulator y (List.take_sublist i _)

theorem Safe.term {v : Grid p (n+1)} (h : Safe M w (n+1) v)
    (y : Word q (n+1)) (a : Fin p) : (gatherTerm M n v y a).natAbs ≤ 2^w := by
  have mem : gatherTerm M n v y a ∈ List.ofFn (gatherTerm M n v y) :=
    List.mem_ofFn.mpr ⟨a,rfl⟩
  simpa only [List.sum_singleton] using h.accumulator y (List.singleton_sublist.mpr mem)

theorem Safe.output {v : Grid p n} (h : Safe M w n v) (y : Word q n) :
    (read q n (run M n v).1 y).natAbs ≤ 2^w := by
  cases n with
  | zero => rw [Safe] at h; exact h
  | succ n =>
    rw [← gather_sum]
    exact h.accumulator y (.refl _)

/-- Each level multiplies by one coefficient of magnitude at most 2^k
and accumulates at most 2^k such products. -/
theorem run_safe (M : Matrix p q) (n : Nat) (v : Grid p n) (k w : Nat)
    (hp : p ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k)
    (hv : ∀ x, (read p n v x).natAbs ≤ 2^w) : Safe M (2*k*n+w) n v := by
  induction n with
  | zero =>
    rw [Safe, Nat.mul_zero, Nat.zero_add]
    exact hv Fin.elim0
  | succ n ih =>
    let slices : Vector (Grid p n) p := v
    have child (a : Fin p) : Safe M (2*k*n+w) n slices[a.val] := by
      apply ih
      intro x
      rw [← read_snoc]
      exact hv _
    rw [Safe]
    refine ⟨fun a => (child a).mono (by rw [Nat.mul_succ]; omega), ?_⟩
    intro y xs sub
    have term (a : Fin p) : (gatherTerm M n v y a).natAbs ≤ 2^(2*k*n+w) * 2^k := by
      simp only [gatherTerm, Vector.getElem_ofFn, Int.natAbs_mul]
      exact Nat.mul_le_mul ((child a).output _) (hc _ _)
    apply Nat.le_trans (sigma_sublist_bound _ _ _ term sub)
    apply Nat.le_trans (Nat.mul_le_mul_right _ hp)
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_succ]
    exact Nat.le_of_eq (congrArg (fun z : Nat => 2^z) (by omega))

end MSSC.Kron
