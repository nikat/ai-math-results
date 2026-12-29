import ClockSpectra.BinaryDivisibility

/-! A total executable classifier for binary tables. The input consists of
arbitrary finite right-hand sides. No search bound is needed. -/
namespace ClockSpectra.Binary

variable {α : Type} [DecidableEq α] {P : Table α} {A B : α}

def mixed (P : Table α) (A B : α) : Label :=
  if P B = [] then erasing P A
  else if P B = [B,B] then
    if (P A).count A = 0 then .III else .II
  else if P A = [B] ∧ P B = [A,A,A,A] then .III
  else .I

theorem mixed_correct (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : parity (P A) = true) (hb : parity (P B) = false) :
    HasClass P (mixed P A B) := by
  unfold mixed
  split
  next he => exact erasing_correct ne c he
  next he =>
    split
    next h2 => exact closed_even ne c ha h2
    next h2 =>
      by_cases h₁ : (P A).length = 1
      · obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp h₁
        rcases c i with hi'|hi'
        · rw [hi'] at hi
          rw [ite_eq_right (fun ⟨h,_⟩ => ne (List.cons.inj (hi.symm.trans h)).1)]
          exact copy_class ne c hi hb he h2
        · rw [hi'] at hi
          simpa [hi] using cross_case ne c hi hb he h2
      · have hl : 3 ≤ (P A).length := by simp [parity] at ha; omega
        have hn : 2 ≤ (P B).length := by
          have : (P B).length ≠ 0 := fun e => he (List.length_eq_zero_iff.mp e)
          simp [parity] at hb; omega
        rw [ite_eq_right (fun ⟨h,_⟩ => h₁ (by rw [h]; rfl))]
        apply classI
        rintro ⟨w,hw⟩
        have all (i) : 2 ≤ (P i).length := by
          rcases c i with h|h <;> rw [h] <;> omega
        obtain ⟨i,hi,hs⟩ := terminal all hw.1 (pulse_word hw)
        rcases c i with he'|he'
        · rw [he'] at hi; omega
        · rw [he'] at hi hs
          apply h2
          apply pair_of_sole _ hi
          intro j hj
          rcases c j with hj'|hj'
          · have := hs j hj
            rw [hj'] at this; omega
          · exact hj'

def classify (P : Table α) (A B : α) : Label :=
  match parity (P A), parity (P B) with
  | true, true => .I
  | false, false => evenClass P A B
  | true, false => mixed P A B
  | false, true => mixed P B A

theorem classify_correct (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B) (P : Table α) :
    HasClass P (classify P A B) := by
  unfold classify
  cases ha : parity (P A) <;> cases hb : parity (P B)
  · exact even_correct c ha hb
  · exact mixed_correct ne.symm (fun i => (c i).symm) hb ha
  · exact mixed_correct ne c ha hb
  · exact odd_only (by intro i; rcases c i with rfl|rfl; exact ha; exact hb)

def binary (P : Table (Fin 2)) : Label := classify P 0 1

theorem binary_correct (P : Table (Fin 2)) : HasClass P (binary P) :=
  classify_correct (by decide : (0 : Fin 2) ≠ 1) (by decide) P

end ClockSpectra.Binary
