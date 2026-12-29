import ClockSpectra.GeneralReflectDefs

/-!
# A short positive witness for the reflection case

One upper token between i and j lower tokens is a clock for the
all-ones mask when the signed difference i-j matches the imbalance
of the two source stripes. This equation is inherited by both
sections. A separate invariant provides a uniform bound.
-/
namespace ClockSpectra.Opposite

variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {l u : Bool → Nat}

def balanced (l u : Bool → Nat) (i j : Nat) : Prop :=
  i + u false + u true = j + l false + l true

def safe (l u : Bool → Nat) (i j : Nat) : Prop :=
  balanced l u i j ∧ i+j ≤ 2*(letters l u + 1)

private theorem balance_step (r x : Bool) (hc : condition r l u)
    (i j : Nat) (hij : safe l u i j) :
    let y := x ^^ decide (i % 2 = 1)
    safe l u ((x.toNat + i)/2 + l y) (u y + ((y ^^ r).toNat + j)/2) := by
  unfold safe balanced letters condition at *
  cases x <;> cases r <;> by_cases hi : i % 2 = 1 <;> simp at hc <;> simp [hi] <;> omega

theorem Profile.safe_step (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) (i j : Nat) (hij : safe l u i j) (x : Bool) :
    ∃ I J, safe l u I J ∧ sweep P x (block P X Y i j) = block P X Y I J := by
  obtain ⟨z,rfl⟩ : ∃ z, x = (s ^^ z) := ⟨s ^^ x,by simp⟩
  refine ⟨_,_,balance_step _ z hc i j hij,?_⟩
  rw [block,sweep_append,sweep_append,h.shifts_step,parity_append,
      h.parity_shifts,Bool.xor_assoc,h.upper,Bool.xor_assoc,← Bool.xor_assoc
      z (decide (i % 2 = 1)) (parity (P X)), h.shifts_step]
  simp only [block,shifts_add,List.append_assoc]

theorem Profile.safe_ones (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) (i j : Nat) (hij : safe l u i j) :
    Realizes P (block P X Y i j) ones := by
  have stay (xs : List Bool) : ∃ I J, safe l u I J ∧
      run P (block P X Y i j) xs = block P X Y I J := by
    induction xs generalizing i j with
    | nil => exact ⟨_,_,hij,rfl⟩
    | cons x xs ih =>
      obtain ⟨I,J,h',e⟩ := h.safe_step hc i j hij x
      rw [run,e]
      exact ih I J h'
  refine ⟨⟨(2*(letters l u + 1))*(P Y).length + (P X).length,fun xs => ?_⟩,fun xs => ?_⟩
  · obtain ⟨I,J,h',e⟩ := stay xs
    rw [e,block_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h'.2) _
  · obtain ⟨I,J,h',e⟩ := stay xs
    rw [e,block,parity_append,parity_append,h.parity_shifts,h.parity_shifts]
    have hb := h'.1
    unfold balanced at hb
    unfold condition at hc
    cases hr : parity (P X) <;> rw [hr] at hc <;> simp at hc <;>
      simp [ones] <;> omega


/-- The upper rule carries at least one eraser in the reflection case. -/
theorem Profile.strict_size (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) : letters l u + 3 ≤ (P X).length := by
  have hh := h.size
  unfold letters at hh ⊢
  unfold condition at hc
  cases hr : parity (P X) <;> rw [hr] at hc <;> simp [parity] at hr hc <;> omega

def imbalance (l u : Bool → Nat) : Int :=
  (l false : Int) + l true - u false - u true

def cost (l u : Bool → Nat) : Nat := (imbalance l u).natAbs + 1

theorem cost_le (l u : Bool → Nat) : cost l u ≤ letters l u + 1 := by
  unfold cost imbalance letters
  omega

/-- Explicit token product of length at most one plus the lower multiplicity. -/
theorem Profile.exact_ones (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) :
    TokenLength P ones (cost l u) := by
  let i := (l false + l true) - (u false + u true)
  let j := (u false + u true) - (l false + l true)
  have len : i+j ≤ letters l u := by unfold i j letters; omega
  have inv : safe l u i j := by
    constructor
    · unfold balanced i j; omega
    · omega
  refine ⟨List.replicate i Y ++ [X] ++ List.replicate j Y,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    unfold i j cost imbalance; omega
  · simpa [block,shifts] using h.safe_ones hc i j inv

end ClockSpectra.Opposite
