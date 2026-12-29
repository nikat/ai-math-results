import ClockSpectra.GeneralSameWitness
import ClockSpectra.GeneralSameZero
import ClockSpectra.GeneralSameUpper

/-! The full classification and a uniform bound of seven physical
letters in the same-stripe branch above a single adder. -/
namespace ClockSpectra.Same

variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {b : Shape}

def Shape.classOf (b : Shape) (r : Bool) := if b.hit r then Label.III else Label.II

theorem Data.cases (h : Data P X Y E s b) {m : Mask} {n : Nat} (ht : TokenLength P m n) :
    m = zero ∨ (m = ClockSpectra.pulse ∧ b.hit (parity (P X)) = true) := by
  by_cases hd : b.d (parity (P X)) = 0
  · exact .inl (h.zero_case hd ht)
  · exact h.exclusion hd ht

theorem Data.bound (h : Data P X Y E s b) (m : Mask)
    (hm : space (b.classOf (parity (P X))) m) :
    ∃ j, j ≤ 3 ∧ TokenLength P (shift m) j := by
  have hz (he : shift m = zero) : ∃ j, j ≤ 3 ∧ TokenLength P (shift m) j := by
    rw [he]; exact ⟨0,by decide,identity_length_zero P⟩
  unfold Shape.classOf at hm
  split at hm
  next hc =>
    cases hb : m 1
    · exact hz (by funext i; cases i with
                   | zero => exact hb
                   | succ j => exact hm j)
    · have hp : shift m = ClockSpectra.pulse := by
        funext i
        cases i with
        | zero => exact hb
        | succ j => exact hm j
      rw [hp]
      exact h.pulse hc
  next => exact hz (funext hm)

theorem Data.program (h : Data P X Y E s b) (m : Mask)
    (hm : space (b.classOf (parity (P X))) m) :
    ∃ k, k ≤ 7 ∧ ProgramLength P m k := by
  obtain ⟨j,hj,ht⟩ := h.bound _ hm
  have he : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
  have hw := (length_with_eraser h.erase (m 0) (shift m) (2*j+(m 0).toNat)).mpr ⟨j,rfl,ht⟩
  rw [he] at hw
  exact ⟨_,by cases m 0 <;> simp <;> omega,hw⟩

theorem Data.exact_class (h : Data P X Y E s b) :
    HasClass P (b.classOf (parity (P X))) := by
  intro m
  constructor
  · intro hw
    obtain ⟨_,ht⟩ := (suffix_member_iff P (shift m)).mp ⟨m,hw,rfl⟩
    rcases h.cases ht with hz|⟨hp,hh⟩
    · unfold Shape.classOf
      split
      · exact fun i => congrFun hz (i+1)
      · exact fun i => congrFun hz i
    · rw [Shape.classOf,hh]
      exact fun i => congrFun hp (i+1)
  · intro hm
    obtain ⟨k,_,hk⟩ := h.program _ hm
    exact (spectrum_iff_length ..).mpr ⟨k,hk⟩

end ClockSpectra.Same
