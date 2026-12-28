import SerialTag32.CompactSpace

/-! Main upper theorem with row counts and an explicit integer
logarithm. All three conclusions refer to exactly the same input word.
The local bound is reset at the start of each simulated instruction. -/
namespace SerialTag32.Compact
open Source Stacks

def D (rows : Nat) := rows * (rows+1).log2

theorem compare_cost (m : Nat) : cost m ≤ 2 * D (m+1) := by
  have a : 1 ≤ (m+1+1).log2 := (Nat.le_log2 (by omega)).mpr (by simp)
  have b : m.log2 ≤ (m+1+1).log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    by_cases z : m=0
    · subst m;decide
    have := Nat.log2_self_le z;omega
  unfold cost D
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

variable {m : Nat} {p : Program (m+1)}
  {s : Source.State (Fin (m+1))} {w : Word}

/-- Every literal deletion belongs to a simulated instruction. The
statement works for both finite and infinite source runs and includes
the constant post-halt extension. -/
theorem every_time (r : Represents p s w) (i : Nat) :
    ∃ j ≤ i, (run i w).length ≤ bound m (size (iter p s j)) := by
  induction i using Nat.strongRecOn generalizing s w with
  | ind i ih =>
    cases e : Source.step p s with
    | none => exact ⟨0,by omega,finish r e i⟩
    | some t =>
      obtain ⟨n,pos,_,next,b⟩ := Compact.advance r e
      by_cases small : i < n
      · exact ⟨0,by omega,b _ small⟩
      obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
      obtain ⟨j,l,q⟩ := ih k (by omega) next
      have h (a : Nat) : iter p s (a+1) = iter p t a := by
        induction a with
        | zero => simp [iter,e]
        | succ a step => rw [iter,step];rfl
      exact ⟨j+1,by omega,by rw [eq,run_add,h];exact q⟩

/-- A one-row unconditional self-jump does not leak storage, even
over an unbounded number of raw steps. -/
theorem empty_loop (i : Nat) :
    (run i (Compact.input (m:=0) (fun _ => .jump 0) [] [])).length ≤ 10^150 := by
  let p : Program 1 := fun _ => .jump 0
  let s := Source.start [] [] 0
  have r : Represents p s (Compact.input p [] []) := .inl rfl
  obtain ⟨j,_,b⟩ := every_time r i
  have loop (j : Nat) : iter p s j = s := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,ih];rfl
  rw [loop] at b
  exact b

/-- The upper theorem. D rounds the binary logarithm down, so the
inequalities also hold with the manuscript's real logarithm. -/
theorem upper :
    alphabet.length = 32 ∧ alphabet.Nodup ∧
    (∀ a : Letter, a ∈ alphabet ∧ (prod a).length ≤ 4) ∧
    (∀ m (p : Program (m+1)) x y,
      let w := Compact.input p x y
      let s := Source.start x y m
      Refinement.Correct p s w ∧
      w.length ≤ 2*10^27 * (D (m+1) + x.length + y.length) ∧
      Represents p s w) ∧
    (∀ m (p : Program (m+1)) s w, Represents p s w →
      let B := 2*10^150 * (D (m+1) + size s)
      match Source.step p s with
      | none => ∀ i, (run i w).length ≤ B
      | some t => ∃ n, 0 < n ∧ Quiet n w (run n w) ∧ Represents p t (run n w) ∧
          ∀ i < n, (run i w).length ≤ B) := by
  refine ⟨tableSpec.1,tableSpec.2.1,tableSpec.2.2.1,?_,?_⟩
  · intro m p x y
    refine ⟨Compact.correct _ _,?_,.inl rfl⟩
    exact Nat.le_trans (encoder_upper _ _ _) (by have := compare_cost m;omega)
  · intro m p s w h
    have b : bound m (size s) ≤ 2*10^150 * (D (m+1)+size s) := by
      unfold bound;have := compare_cost m;omega
    cases e : Source.step p s with
    | none => exact fun i => Nat.le_trans (finish h e i) b
    | some t =>
      obtain ⟨n,l,q,r,a⟩ := Compact.advance h e
      exact ⟨n,l,q,r,fun i hi => Nat.le_trans (a i hi) b⟩

end SerialTag32.Compact
