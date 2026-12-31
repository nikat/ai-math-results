import ClockSpectra.Model

/-!
# Eventual periodicity for arbitrary finite tables

The zero-input trajectory of a bounded word visits a finite list of states.
A repeated state bounds the sum of preperiod and period by 1 + n + ... + n^B,
where n is the alphabet size and B is any uniform bound on descendant lengths.
The bound is per witness.
-/

namespace ClockSpectra

def wordBound (n : Nat) : Nat → Nat
  | 0 => 1
  | B+1 => n * wordBound n B + 1

private def words (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | B+1 => [] :: (List.ofFn (fun i : Fin n => i)).flatMap
      (fun i => (words n B).map (List.cons i))

private theorem words_length (n B : Nat) : (words n B).length = wordBound n B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [words, List.length_cons, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [show (fun _ : Fin n => wordBound n B) = Function.const _ (wordBound n B) from rfl,
      List.map_const, List.length_ofFn, List.sum_replicate_nat, wordBound]

private theorem in_words {n B : Nat} {w : List (Fin n)} (h : w.length ≤ B) :
    w ∈ words n B := by
  induction B generalizing w with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h), words]
  | succ B ih =>
    rw [words, List.mem_cons]
    cases w with
    | nil => exact Or.inl rfl
    | cons i u =>
      exact Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,
        List.mem_map.mpr ⟨u,ih (Nat.le_of_succ_le_succ h),rfl⟩⟩)

/-- A trajectory in a finite list repeats within its first length plus one visits. -/
theorem repeat_state {α : Type} (states : List α) (f : Nat → α)
    (h : ∀ i, f i ∈ states) :
    ∃ i j, i < j ∧ j ≤ states.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro hn
  let l := List.range (states.length + 1)
  have distinct : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj hij he
    exact hn ⟨i,j,hij,Nat.le_of_lt_succ (List.mem_range.mp hj),he⟩
  have sub : l.map f ⊆ states := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h i
  have hl := distinct.length_le_of_subset sub
  rw [List.length_map,List.length_range] at hl
  omega

private theorem run_concat {α : Type} (P : Table α) (w : List α) (xs ys : List Bool) :
    run P w (xs ++ ys) = run P (run P w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => exact ih (sweep P x w)

/-- A witness with known growth bound supplies a finite period bound. -/
theorem periodicity_bound {n B : Nat} {P : Table (Fin n)} {w : List (Fin n)} {m : Mask}
    (hb : ∀ xs, (run P w xs).length ≤ B) (ht : Translates P w m) :
    ∃ d N : Nat, 0 < d ∧ N + d ≤ wordBound n B ∧ ∀ j : Nat, N ≤ j → m (j+d) = m j := by
  let f (i : Nat) := run P w (List.replicate i false)
  obtain ⟨i,j,hij,hle,he⟩ :=
    repeat_state (words n B) f (fun k => in_words (hb (List.replicate k false)))
  rw [words_length] at hle
  refine ⟨j-i,i,by omega,by omega,?_⟩
  intro k hk
  have at_depth (t u : Nat) : parity (run P (f t) (List.replicate u false)) = m (t+u) := by
    unfold f
    rw [← run_concat, List.replicate_append_replicate, ht, List.length_replicate]
  have cycle := at_depth i (k-i)
  rw [he, at_depth, show i+(k-i) = k by omega, show j+(k-i) = k+(j-i) by omega] at cycle
  exact cycle

/-- Every bounded XOR clock over a finite alphabet has an eventually periodic mask. -/
theorem spectrum_eventually_periodic {n : Nat} {P : Table (Fin n)} {m : Mask}
    (h : spectrum P m) :
    ∃ d N : Nat, 0 < d ∧ ∀ j : Nat, N ≤ j → m (j+d) = m j := by
  obtain ⟨w,⟨B,hb⟩,ht⟩ := h
  obtain ⟨d,N,hd,_,hperiod⟩ := periodicity_bound hb ht
  exact ⟨d,N,hd,hperiod⟩

end ClockSpectra
