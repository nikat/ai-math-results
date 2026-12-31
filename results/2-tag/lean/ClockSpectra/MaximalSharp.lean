import ClockSpectra.BoundedPowers
import ClockSpectra.PrimitiveSpectrum
import ClockSpectra.PrescribedPeriod

/-! Examples attaining the uniform bounds within V, VI, VII. -/
namespace ClockSpectra.Maximal
open SectionLaw

/-- With 0,1,2 denoted by E,B,C, use E ↦ ε, B ↦ EC, C ↦ E or ECC. -/
def sharpTable (s : Bool) : Table Letters := fun i =>
  if i = 0 then [] else if i = 1 then [0,2] else if s then [0,2,2] else [0]

private theorem sharpLaw (s : Bool) : SectionLaw (sharpTable s) false s false := by
  constructor <;> revert s <;> decide

private theorem sharpSep (s : Bool) : Separates (sharpTable s) := by
  right
  exact ⟨⟨1,by cases s <;> rfl⟩,by unfold distinct; cases s <;> decide⟩

private theorem checked {P : Table Letters} {r s t : Bool} (g : SectionLaw P r s t)
    (h : ∀ i, tokenTest P r s t [0,1,2] i = true) : AllBounded P :=
  fun i => (Primitive.single_iff P i).mpr ((g.tokenTest_iff [0,1,2] (by decide) i).mp (h i))

private theorem sharpBounded (s : Bool) : AllBounded (sharpTable s) :=
  checked (sharpLaw s) (by cases s <;> decide)

/-- An unmarked example, E ↦ ε, B ↦ E, C ↦ BB. -/
def flatTable : Table Letters := fun i => if i = 0 then [] else if i = 1 then [0] else [1,1]

theorem sharp_five :
    SectionLaw flatTable false false false ∧
    (∀ i, shear flatTable (flatTable i) = false) ∧
    Minimum (ProgramLength flatTable (prepend true (continuation false false true true))) 5 := by
  have g : SectionLaw flatTable false false false := by constructor <;> decide
  have hb := checked g (by decide)
  have sep : Separates flatTable := Or.inl ⟨by decide,by unfold distinct; decide⟩
  let u := continuation false false true true
  have hu : Follows false false u := fun n => continuation.eq_3 _ _ _ _ n
  have spec : spectrum flatTable (prepend true u) :=
    (spectrum_iff g hb sep _).mpr hu
  have flat : ∀ i, shear flatTable (flatTable i) = false := by decide
  refine ⟨g,flat,g.all_long ⟨0,(Primitive.single_iff _ _).mp (hb 0)⟩ spec
    2 (Nat.le_refl _) (by intro i _ h; rw [flat] at h; contradiction),?_⟩
  intro n hn
  obtain ⟨_,j,hn,hj,_⟩ := (length_iff g hb true u _).mp hn
  have miss : ∀ k : Fin 2, (true,false,true) ∉ powers flatTable k.val := by decide
  have ge : 2 ≤ j := by
    apply Nat.le_of_not_gt
    intro lt
    exact miss ⟨j,lt⟩ (mem_powers.mpr hj)
  simp at hn
  omega

def expensive (s : Bool) := prepend true (continuation false s false true)

theorem sharp_nine (s : Bool) :
    HasClass (sharpTable s) (name false s) ∧
      Minimum (ProgramLength (sharpTable s) (expensive s)) 9 := by
  have g := sharpLaw s
  have hb := sharpBounded s
  have sep := sharpSep s
  let u := continuation false s false true
  have hu : Follows false s u := fun n => continuation.eq_3 _ _ _ _ n
  refine ⟨(class_iff _ rfl).mpr ⟨sep,hb,false,g⟩,long g hb sep hu true (Nat.le_refl 4),?_⟩
  intro n hn
  obtain ⟨_,j,hn,hj,_⟩ := (length_iff g hb true u _).mp hn
  have miss : ∀ k : Fin 4, (false,false,true) ∉ powers (sharpTable s) k.val := by
    cases s <;> decide
  have ge : 4 ≤ j := by
    apply Nat.le_of_not_gt
    intro lt
    have a : u 0 = false := continuation.eq_1 _ _ _ _
    have c : u 1 = true := continuation.eq_2 _ _ _ _
    rw [a,c] at hj
    exact miss ⟨j,lt⟩ (mem_powers.mpr hj)
  simp at hn
  omega

theorem sharp_seven :
    HasClass (PrescribedPeriod.rules 1) .VII ∧
    Minimum (ProgramLength (PrescribedPeriod.rules 1) (fun _ => true)) 7 :=
  ⟨PrescribedPeriod.spectrum_iff 1,PrescribedPeriod.minimum_length
    (n := 1) (m := fun _ => true) (fun _ => rfl)⟩

end ClockSpectra.Maximal
