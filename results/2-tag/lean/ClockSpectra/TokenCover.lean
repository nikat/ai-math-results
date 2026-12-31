import ClockSpectra.Interleaving

/-!
# The first common token length gives the largest program minimum

One bounded translating token, even one with nonzero mask, suffices.
The proof uses only interleaving and concatenation. The alphabet and
productions are arbitrary.
-/
namespace ClockSpectra
variable {α : Type} {P : Table α} {u v : Mask} {j k d : Nat}

theorem TokenLength.plus (hu : TokenLength P u j) (hv : TokenLength P v k) :
    TokenLength P (add u v) (j+k) := by
  obtain ⟨w,rfl,x⟩ := hu
  obtain ⟨z,rfl,y⟩ := hv
  exact ⟨w++z,List.length_append,by rw [List.flatMap_append]; exact realizes_add x y⟩

/-- A two-token identity fills every length after a consecutive pair. -/
theorem odd_program_iff (pad : TokenLength P zero 2) (u : Mask) (j : Nat) :
    ProgramLength P (prepend true u) (2*j+1) ↔ ∀ k, j ≤ k → TokenLength P u k := by
  rw [interleaving]
  constructor
  · rintro ⟨l,e,h,h'⟩ k le
    simp at e
    obtain rfl : j = l := by omega
    have pair : TokenLength P u k ∧ TokenLength P u (k+1) := by
      induction le with
      | refl => exact ⟨h,h'⟩
      | step _ ih =>
        have eq : add u zero = u := by funext i; simp [add,zero]
        exact ⟨ih.2,eq ▸ ih.1.plus pad⟩
    exact pair.1
  · exact fun h => ⟨j,rfl,h _ (Nat.le_refl _),h _ (Nat.le_succ _)⟩

/-- All attainable suffixes occur at this one token length. -/
def TokenCover (P : Table α) (d : Nat) :=
  ∀ u, (∃ k, TokenLength P u k) → TokenLength P u d

/-- Add the same token twice, choosing a fresh representative in between. -/
theorem TokenCover.step (h : TokenCover P d) (one : TokenLength P v 1) :
    TokenCover P (d+1) := by
  rintro u ⟨k,hu⟩
  have eq : add (add u v) v = u := by funext i; simp [add]
  exact eq ▸ (h _ ⟨k+1,hu.plus one⟩).plus one

private theorem two (one : TokenLength P v 1) : TokenLength P zero 2 := by
  have eq : add v v = zero := by funext i; simp [add,zero]
  exact eq ▸ one.plus one

/-- A uniform price bound is equivalent to simultaneous availability. -/
theorem TokenCover.bound_iff (one : TokenLength P v 1) (d : Nat) :
    TokenCover P d ↔ ∀ m, spectrum P m → ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k := by
  constructor
  · intro all
    have next := all.step one
    have make (u) (hu : ∃ k, TokenLength P u k) (a) :
        ProgramLength P (prepend a u) (2*d+a.toNat) := by
      refine (interleaving ..).mpr ⟨d,rfl,all _ hu,?_⟩
      cases a
      · exact all _ hu
      · exact next _ hu
    intro m hm
    have eq : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
    have h := make (shift m) ((suffix_member_iff ..).mp ⟨m,hm,rfl⟩) (m 0)
    rw [eq] at h
    exact ⟨_,Nat.add_le_add_left (by cases m 0 <;> decide) _,h⟩
  · intro bound u hu
    have hp : spectrum P pulse := by
      by_cases hz : v = zero
      · exact (pulse_iff_consecutive P).mpr ⟨0,identity_length_zero _,hz ▸ one⟩
      obtain ⟨m,hm,e⟩ := (suffix_member_iff ..).mpr ⟨_,one⟩
      exact spectrum_pulse (spectrum_shift hm) (e ▸ hz)
    obtain ⟨m,hm,rfl⟩ := (suffix_member_iff ..).mpr hu
    have odd := spectrum_add hp (spectrum_clear hm)
    have eq : add pulse (prepend false (shift m)) = prepend true (shift m) := by
      funext i; cases i <;> simp [add,prepend,pulse,zero]
    rw [eq] at odd
    obtain ⟨k,le,hk⟩ := bound _ odd
    obtain ⟨j,rfl,_,_⟩ := (interleaving ..).mp hk
    exact (odd_program_iff (two one) _ j).mp hk _ (by simp at le; omega)

namespace Maximal

def Worst (P : Table α) (n : Nat) :=
  (∀ m, spectrum P m → ∃ k, k ≤ n ∧ ProgramLength P m k) ∧
  ∃ m, Minimum (ProgramLength P m) n

/-- Every attainable suffix at length d gives an upper bound of 2d+1.
One missing suffix at d-1 supplies the matching lower bound. -/
theorem first_cover (one : TokenLength P v 1) (all : TokenCover P d)
    (miss : ∀ j, j+1=d → ¬ TokenCover P j) : Worst P (2*d+1) := by
  constructor
  · exact (TokenCover.bound_iff one d).mp all
  · obtain ⟨u,hu,hole⟩ : ∃ u, (∃ k, TokenLength P u k) ∧
        ∀ j, j+1=d → ¬ TokenLength P u j := by
      cases d with
      | zero => exact ⟨zero,⟨_,identity_length_zero _⟩,by simp⟩
      | succ j =>
        apply Classical.byContradiction
        intro bad
        exact miss j rfl fun u h => Classical.byContradiction fun no =>
          bad ⟨u,h,fun l e => Nat.succ.inj e ▸ no⟩
    refine ⟨_,(interleaving P true u _).mpr ⟨d,rfl,all u hu,all.step one u hu⟩,?_⟩
    intro k hk
    obtain ⟨j,rfl,_,_⟩ := (interleaving ..).mp hk
    have later := (odd_program_iff (two one) u j).mp hk
    have ge : d ≤ j := Nat.le_of_not_gt fun lt =>
      hole (d-1) (by omega) (later _ (by omega))
    simp; omega

end Maximal
end ClockSpectra
