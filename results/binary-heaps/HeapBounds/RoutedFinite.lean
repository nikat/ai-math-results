import HeapBounds.VisitSystem

/-! Finiteness of the alphabets used for all non-retired groups.
No enumeration of the upper alphabets is needed. -/
namespace HeapBounds.Truncation.Concrete
noncomputable section

namespace Level
variable {n v c p : ℕ} (a : Level n v c p)

class Alphabet : Prop where
  known : Finite a.Known
  other : Finite a.Other
  pending : Finite a.Pending

attribute [local instance] Alphabet.known Alphabet.other Alphabet.pending
variable [alphabet : Alphabet a]
include alphabet

local instance states : Fintype a.S := by
  let _ := Fintype.ofFinite a.Known
  let _ := Fintype.ofFinite a.Other
  unfold S
  infer_instance

theorem finite_known : Finite a.Directed := by
  let _ := Fintype.ofFinite a.Known
  let f : (a.S × a.S) ⊕ (Bool × a.Known × a.S) → a.Directed
    | .inl (x,y) => .d x y
    | .inr (b,x,y) => .e b x y
  apply Finite.of_surjective f
  rintro (⟨x,y⟩|⟨b,x,y⟩)
  · exact ⟨.inl (x,y),rfl⟩
  · exact ⟨.inr (b,x,y),rfl⟩

theorem finite_other : Finite a.Plain := by
  let _ := Fintype.ofFinite a.Pending
  let f : (a.S × a.S) ⊕ (a.Pending × a.S) → a.Plain
    | .inl (x,y) => .u x y
    | .inr (x,y) => .q x y
  apply Finite.of_surjective f
  rintro (⟨x,y⟩|⟨x,y⟩)
  · exact ⟨.inl (x,y),rfl⟩
  · exact ⟨.inr (x,y),rfl⟩

theorem Alphabet.next (hp : p ≤ v+1) : Alphabet (a.next hp) :=
  ⟨finite_known a,finite_other a,inferInstanceAs (Finite (a.S × a.S))⟩

theorem Alphabet.upper (ne : IsEmpty a.Pending) : Alphabet (a.upper ne) :=
  ⟨finite_known a,finite_other a,inferInstanceAs (Finite Empty)⟩

theorem Alphabet.seal : Alphabet a.sealBoundary :=
  ⟨alphabet.known,alphabet.other,inferInstanceAs (Finite Empty)⟩

theorem pair_finite : Finite a.Pair := by unfold Pair; infer_instance
theorem state_finite : Finite a.S := by infer_instance
end Level

open Level
local instance a3 : Alphabet triple :=
  ⟨inferInstanceAs (Finite Unit),inferInstanceAs (Finite Unit),inferInstanceAs (Finite Unit)⟩
local instance a7 : Alphabet seven := Alphabet.next triple (by decide)
local instance a15 : Alphabet fifteen := Alphabet.next seven (by decide)
local instance a31 : Alphabet thirtyOne := Alphabet.next fifteen (by decide)
local instance raw : Alphabet unsealed := Alphabet.next thirtyOne (by decide)
local instance a63 : Alphabet layer5 := Alphabet.seal unsealed
local instance a127 : Alphabet layer6 := Alphabet.upper layer5 ⟨Empty.elim⟩
local instance a255 : Alphabet layer7 := Alphabet.upper layer6 ⟨Empty.elim⟩

theorem pool_finite : Finite layer5.S := state_finite layer5
theorem first_finite : Finite thirtyOne.Pair := pair_finite thirtyOne
theorem six_finite : Finite layer5.Pair := pair_finite layer5
theorem seven_finite : Finite layer6.Pair := pair_finite layer6
theorem eight_finite : Finite layer7.Pair := pair_finite layer7

end
end HeapBounds.Truncation.Concrete
