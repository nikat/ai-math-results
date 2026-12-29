import ClockSpectra.ProfileProof

/-!
# Short separating tests

A nonzero suffix forces a pulse or a constant tail. Once a lower
certificate has established an entire row, only the listed probes
can be needed to rule out proper superclasses.
-/
namespace ClockSpectra.Profile
open Window

def probes : Label → List Tail
  | .II => [one,flat]
  | .III => [two,flat]
  | .IV => [one,odd]
  | _ => []

def Missing (P : Rules) (t : Tail) := ¬∃ j, TokenLength P (tail t) j

theorem tests {P : Rules} (he : P 2 = []) {c : Label} (hc : c ≠ .I)
    {d : Nat} (lo : Lower P c d) (no : ∀ t ∈ probes c, Missing P t) :
    Settled P c d := by
  obtain ⟨b,hb,_⟩ := classification_three P
  have hn : b ≠ .I := by
    intro e
    have h : spectrum P pulse := ⟨[2],realizes_iff.mpr ⟨rfl,fun x => by
      cases x
      · change Realizes P (P 2 ++ []) zero
        rw [he]; exact realizes_nil _
      · exact realizes_nil _⟩⟩
    rw [e] at hb
    exact Bool.false_ne_true ((hb pulse).mp h 0).symm
  have equiv (t : Tail) : (∃ j, TokenLength P (tail t) j) ↔ t ∈ tails b := by
    rw [← codes_iff hn false,mem_codes,← space_read,← hb,join]
    constructor
    · rintro ⟨j,hj⟩
      exact (spectrum_iff_length ..).mpr
        ⟨_,(length_with_eraser he ..).mpr ⟨j,rfl,hj⟩⟩
    · exact fun hm => (suffix_member_iff ..).mp ⟨_,hm,rfl⟩
  have sub : ∀ t ∈ tails c, t ∈ tails b := by
    intro t ht
    obtain ⟨j,_,hj⟩ := lo t ht
    exact (equiv t).mp ⟨j,hj⟩
  have dis : ∀ t ∈ probes c, t ∉ tails b :=
    fun t ht e => no t ht ((equiv _).mpr e)
  have check (i j : Label) :
      i ≠ .I → j ≠ .I →
      (tails i).all (fun t => decide (t ∈ tails j)) = true →
      (probes i).all (fun t => decide (t ∉ tails j)) = true → i = j := by
    cases i <;> cases j <;> decide
  have eq := check c b hc hn (List.all_eq_true.mpr (fun t ht => decide_eq_true (sub t ht)))
    (List.all_eq_true.mpr (fun t ht => decide_eq_true (dis t ht)))
  subst b
  exact settle he hc lo (fun t => (equiv t).mp)

end ClockSpectra.Profile
