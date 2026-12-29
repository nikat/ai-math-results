import ClockSpectra.Interleaving

/-!
# Short certificates for two-bit suffixes

A successful test exhibits a bounded word. Failure of the short search gives
no exclusion. A separate test proves that every production product disappears
within two sweeps, irrespective of its length.
-/

namespace ClockSpectra.Cost

private def candidates : List (List (Fin 3)) :=
  [[], [0], [1], [0,0], [1,1], [0,1], [1,0], [0,0,1], [0,1,1],
   [1,1,0], [1,0,0], [0,1,0], [1,0,1], [0,1,0,1], [1,0,1,0]]

private def emptyChildren (P : Table (Fin 3)) (w : List (Fin 3)) : Bool :=
  (sweep P false w).isEmpty && (sweep P true w).isEmpty

private theorem emptyChildren_spec {P : Table (Fin 3)} {w : List (Fin 3)}
    (h : emptyChildren P w = true) (x : Bool) : sweep P x w = [] := by
  simp only [emptyChildren, Bool.and_eq_true, List.isEmpty_iff] at h
  cases x
  · exact h.1
  · exact h.2

/-- A search for the two-bit suffix ab followed by zeros. Candidates are
index words, so length is measured before expansion. -/
def positive (P : Table (Fin 3)) (d : Nat) (a b : Bool) : Bool :=
  candidates.any fun u =>
    let w := u.flatMap P
    let check := fun x => (parity (sweep P x w) == b) && emptyChildren P (sweep P x w)
    decide (u.length ≤ d) && (parity w == a) && check false && check true

theorem positive_spec (P : Table (Fin 3)) (d : Nat) (a b : Bool)
    (h : positive P d a b = true) :
    ∃ n, n ≤ d ∧ TokenLength P (prepend a (prepend b zero)) n := by
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
  obtain ⟨⟨⟨hd,ha⟩,h₀⟩,h₁⟩ := hu
  refine ⟨u.length,hd,u,rfl,realizes_iff.mpr ⟨ha,?_⟩⟩
  intro x
  have hx : parity (sweep P x (u.flatMap P)) = b ∧
      emptyChildren P (sweep P x (u.flatMap P)) = true := by
    cases x
    · exact h₀
    · exact h₁
  refine realizes_iff.mpr ⟨hx.1,?_⟩
  intro y
  rw [emptyChildren_spec hx.2 y]
  exact realizes_nil P

/-- Each individual token has four empty grandchildren. -/
def dies (P : Table (Fin 3)) : Bool :=
  [0,1,2].all fun i =>
    emptyChildren P (sweep P false (P i)) && emptyChildren P (sweep P true (P i))

/-- The section product identity preserves extinction even though the bits
entering later factors depend on the preceding factors. -/
theorem dies_spec (P : Table (Fin 3)) (h : dies P = true)
    {m : Mask} {n : Nat} (ht : TokenLength P m n) :
    shift (shift m) = zero := by
  have one (i) (x y : Bool) : sweep P y (sweep P x (P i)) = [] := by
    have hi := List.all_eq_true.mp h i
      ((by decide : ∀ k : Fin 3, k ∈ ([0,1,2] : List (Fin 3))) i)
    rw [Bool.and_eq_true] at hi
    cases x
    · exact emptyChildren_spec hi.1 y
    · exact emptyChildren_spec hi.2 y
  have product (u : List (Fin 3)) (x y : Bool) :
      sweep P y (sweep P x (u.flatMap P)) = [] := by
    induction u generalizing x y with
    | nil => rfl
    | cons i u ih =>
      rw [List.flatMap_cons,sweep_append,sweep_append,one,ih,List.nil_append]
  obtain ⟨u,_,hw⟩ := ht
  have tail := (realizes_step (realizes_step hw false) false).2
  rw [product] at tail
  funext j
  simpa [zero] using (tail (List.replicate j false)).symm

end ClockSpectra.Cost
