import ClockSpectra.Cap3CoverProof
import ClockSpectra.Cap3CoverCheck

/-!
# Finite cover at production cap three

After placing productions of lengths three and two first, any table
left over by the decision procedure has one of 31 forms,
up to relabeling. The statement is an upper bound on the residual list.
It remains true if later stages solve more of these forms.
-/
namespace ClockSpectra.Decision.Cap3
open Profile Pump
variable {P : Rules}

theorem representative_count : representatives.length = 31 := by decide

theorem cover (h : solve P = none) (hc : ∀ i, (P i).length ≤ 3)
    (h0 : (P 0).length = 3) (h1 : (P 1).length = 2) :
    raw P ∈ representatives := by
  have hw (i) := mem_words ((unresolved h).nonempty i) (hc i)
  have ha := mem_blocks (P 0)
  have hb := mem_blocks (P 1)
  rw [h0] at ha
  rw [h1] at hb
  have ht : check (table (raw P)) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ ha)
      _ hb) _ (hw 2)
  rw [raw_spec] at ht
  exact of_decide_eq_true (listed_of_check h hc ht)

theorem transfer {L : Label} (t : Letter × Letter)
    (h : HasClass (table (raw (NonErase.normalize P t))) L) : HasClass P L := by
  rw [raw_spec] at h
  exact NonErase.normalize_back (t := t) h

end ClockSpectra.Decision.Cap3
