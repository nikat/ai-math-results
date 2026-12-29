import ClockSpectra.ProfileProof
import ClockSpectra.Extremum

/-! Relabel both rules and initial words, preserving every cost. -/
namespace ClockSpectra.Profile
abbrev Letter := Fin 3

def transpose (i j x : Letter) : Letter := if x = i then j else if x = j then i else x

theorem involution : ∀ i j x : Letter, transpose i j (transpose i j x) = x := by decide

def exchange (P : Rules) (i j : Letter) : Rules := fun x =>
  (P (transpose i j x)).map (transpose i j)

theorem exchange_length {P : Rules} {i j : Letter} {k : Nat} {m : Mask} :
    ProgramLength (exchange P i j) m k ↔ ProgramLength P m k := by
  have eq (x) : (P x).map (transpose i j) = exchange P i j (transpose i j x) := by
    simp [exchange,involution]
  constructor
  · rintro ⟨u,rfl,hu⟩
    refine ⟨u.map (transpose i j),List.length_map _,(realizes_map (transpose i j) eq).mp ?_⟩
    simpa [List.map_map,Function.comp_def,involution] using hu
  · rintro ⟨u,rfl,hu⟩
    exact ⟨u.map (transpose i j),List.length_map _,(realizes_map (transpose i j) eq).mpr hu⟩

theorem exchange_settled {P : Rules} {i j : Letter} {c : Label} {d : Nat}
    (h : Settled (exchange P i j) c d) : Settled P c d := by
  refine ⟨fun m => ?_,fun m hm => ?_⟩
  · rw [← h.1 m,spectrum_iff_length,spectrum_iff_length]
    simp only [exchange_length]
  · obtain ⟨k,hk,ha⟩ := h.2 m hm
    exact ⟨k,hk,exchange_length.mp ha⟩

def flip (P : Rules) := exchange P 0 1

theorem flip_erases {P : Rules} (he : P 2 = []) : flip P 2 = [] := by
  change (P 2).map _ = []
  rw [he]; rfl

theorem count_exchange (P : Rules) (i j a b : Letter) :
    (exchange P i j a).count b = (P (transpose i j a)).count (transpose i j b) := by
  unfold exchange
  induction (P (transpose i j a)) with
  | nil => rfl
  | cons x w ih =>
    have e : transpose i j x = b ↔ x = transpose i j b := by
      constructor <;> intro he
      · rw [← he,involution]
      · rw [he,involution]
    simp [List.count_cons,beq_iff_eq,e,ih]

theorem exchange_capped {P : Rules} {L : Nat} (hc : Cost.Capped L P) :
    Cost.Capped L (flip P) :=
  ⟨flip_erases hc.1,fun i => by rw [flip,exchange,List.length_map]; exact hc.2 _⟩

end ClockSpectra.Profile
