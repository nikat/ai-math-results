import ClockSpectra.PrimitiveForms

/-! Two four-letter tables attaining the primitive cost alternatives.
    Both have the same four suffixes. The marked table needs two tokens
    for the suffix starting with 01. -/
namespace ClockSpectra.ThreeCycle
open Primitive (Solves)

def rules (marked : Bool) : Table Letter
  | (false,false) => []
  | (false,true)  => if marked then [B] else [B,B]
  | (true,true)   => [C,C,E]
  | (true,false)  => if marked then [A,A,A,A,E] else [A,A,E]

abbrev table := rules false

theorem form (b : Bool) : Form (rules b) b true := by
  constructor
  · rfl
  · rintro ⟨a,c⟩; revert a c b; decide
  · rintro ⟨a,c⟩ x; revert a c x b; decide

theorem shape (b : Bool) : Primitive.Shape (rules b) b := (form b).shape

theorem spectrum_iff (b : Bool) (m : Mask) :
    spectrum (rules b) m ↔ Solves (shift m) := by
  obtain ⟨_,hb,hp⟩ := (form b).witness
  exact Primitive.spectrum_iff (shape b) hb hp m

theorem both_minima (b a : Bool) (u : Mask) (h : Solves u) :
    Minimum (ProgramLength (rules b) (prepend a u))
      (a.toNat + 2 * (if u 0 then 1 else if u 1 then 1 + b.toNat else 0)) :=
  (form b).minimum a u h

theorem minimum_length (a : Bool) (u : Mask) (h : Solves u) :
    Minimum (ProgramLength table (prepend a u)) (a.toNat + 2 * (u 0 || u 1).toNat) := by
  have he := both_minima false a u h
  cases h₀ : u 0 <;> cases h₁ : u 1 <;> simpa [h₀,h₁,table] using he

end ClockSpectra.ThreeCycle
