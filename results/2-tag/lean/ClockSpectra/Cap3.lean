import ClockSpectra.Feeding
import ClockSpectra.SingletonCover
import ClockSpectra.Supplement
import ClockSpectra.Cap3Names
import ClockSpectra.Cap3Cover

/-! A classifier for all ternary tables at cap three. The same interface
remains exact on every input on which a later stage returns an answer. -/
namespace ClockSpectra.Decision
open Profile Pump
variable {P : Rules} {c : Label}

def initial := main.thenTry main.renamed
def extensions := supplement.renamed.thenTry pairStage.renamed
def combined := initial.thenTry extensions
def recognize (P : Rules) := combined.run P

theorem recognize_sound (h : recognize P = some c) : HasClass P c := combined.sound h

theorem missed_initial (h : recognize P = none) : initial.run P = none :=
  ((thenTry_none initial extensions).mp h).1

theorem missed_supplement (h : recognize P = none) (i j : Fin 3) :
    supplement.run (NonErase.normalize P (i,j)) = none :=
  renamed_none ((thenTry_none _ _).mp ((thenTry_none initial extensions).mp h).2).1 i j

theorem missed_pair (h : recognize P = none) : pairStage.renamed.run P = none :=
  ((thenTry_none _ _).mp ((thenTry_none initial extensions).mp h).2).2

theorem beyond_three (h : recognize P = none) : ∃ i, 3 < (P i).length := by
  apply Classical.byContradiction
  intro hn
  have cap (i) : (P i).length ≤ 3 := Nat.le_of_not_lt (fun hi => hn ⟨i,hi⟩)
  obtain ⟨ha,hb⟩ := thenTry_none main main.renamed |>.mp (missed_initial h)
  have hr := (unresolved ha).toResidual
  obtain ⟨i,hi⟩ := hr.long
  obtain ⟨j,hj⟩ := Cap3.length_two hr cap
  obtain ⟨⟨a,b⟩,_,hx,hy⟩ := Cap3.two_labels i j (by intro he;subst j;omega)
  let Q := NonErase.normalize P (a,b)
  have no : solve Q = none := renamed_none hb a b
  have hc : ∀ k, (Q k).length ≤ 3 := by
    intro k
    rw [show Q = NonErase.normalize P (a,b) from rfl,Cap3.normalized_size]
    exact cap _
  have hi' : (Q 0).length = 3 := by
    change (NonErase.normalize P (a,b) 0).length = 3
    rw [Cap3.normalized_size,hx]
    have := cap i
    omega
  have hj' : (Q 1).length = 2 := by
    change (NonErase.normalize P (a,b) 1).length = 2
    rw [Cap3.normalized_size,hy,hj]
  exact Cap3.name_failure no (Cap3.cover no hc hi' hj')

theorem capThree (hc : ∀ i, (P i).length ≤ 3) :
    ∃ c, recognize P = some c ∧ HasClass P c := by
  cases he : recognize P with
  | none =>
    obtain ⟨i,hi⟩ := beyond_three he
    exact False.elim (Nat.not_lt_of_le (hc i) hi)
  | some l => exact ⟨l,rfl,recognize_sound he⟩

def classifyThree (P : Rules) (hc : ∀ i, (P i).length ≤ 3) : Label :=
  (recognize P).get (by
    obtain ⟨l,he,_⟩ := capThree hc
    rw [he]
    rfl)

theorem classifyThree_correct (hc : ∀ i, (P i).length ≤ 3) :
    HasClass P (classifyThree P hc) :=
  recognize_sound (Option.some_get _).symm

theorem remaining (h : recognize P = none) :
    Unresolved P ∧ (∃ i, 3 < (P i).length) ∧
      ((∃ i, (P i).count i = 2) ∨ ∃ i j k, FeedingPair P i j k) := by
  have h1 := ((thenTry_none main main.renamed).mp (missed_initial h)).1
  exact ⟨unresolved h1,beyond_three h,alternatives h1⟩

/-- The singleton part of the unrestricted decision is total. -/
theorem noDouble (h : recognize P = none) : ∀ i, (P i).count i ≠ 2 := by
  have aux (i j : Fin 3) := supplement_fail (missed_supplement h i j)
  exact SingletonCover.noDouble ((thenTry_none main main.renamed).mp (missed_initial h)).1
    (fun i j => (aux i j).1) (fun i j => (aux i j).2.1) (fun i j => (aux i j).2.2)

theorem feeding_only (h : recognize P = none) :
    Unresolved P ∧ (∃ i, 3 < (P i).length) ∧
      (∀ i, (P i).count i ≠ 2) ∧ ∃ i j k, FeedingPair P i j k := by
  obtain ⟨h₁,h₂,h₃⟩ := remaining h
  exact ⟨h₁,h₂,noDouble h,h₃.resolve_left (fun ⟨i,hi⟩ => noDouble h i hi)⟩

def classifySource (P : Rules) (hs : ∃ i, (P i).count i = 2) : Label :=
  (recognize P).get (by
    cases h : recognize P with
    | some _ => rfl
    | none => obtain ⟨i,hi⟩ := hs;exact False.elim (noDouble h i hi))

theorem classifySource_correct (hs : ∃ i, (P i).count i = 2) :
    HasClass P (classifySource P hs) :=
  recognize_sound (Option.some_get _).symm

theorem total_of_odd (ho : EqualLink.CompleteOdd) (P : Rules) :
    ∃ c, recognize P = some c ∧ HasClass P c := by
  cases h : recognize P with
  | some c => exact ⟨_,rfl,recognize_sound h⟩
  | none =>
    obtain ⟨_,_,_,i,j,k,hp⟩ := feeding_only h
    exact False.elim (pair_complete_of ho hp (missed_pair h))

def member (P : Rules) (x : MaskInput) := (recognize P).map fun l => MaskInput.contains l x

theorem member_correct {x : MaskInput} {b : Bool} (h : member P x = some b) :
    b = true ↔ spectrum P x.stream := by
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  exact MaskInput.contains_iff_spectrum (recognize_sound hl) x

end ClockSpectra.Decision

