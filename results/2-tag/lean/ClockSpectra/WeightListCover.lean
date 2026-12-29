import ClockSpectra.WeightListRows

/-!
A ledger may use arbitrary names for its three letters. For each connected
candidate, search all six orders and look for the corresponding rules in
the ledger. The labels themselves are checked separately by the ledger.
-/
namespace ClockSpectra.WeightList
open Profile Pump
abbrev Ledger := List (Triple × Label)
def orders : List (Letter × Letter) := [(2,1),(2,0),(1,1),(1,0),(0,1),(0,0)]

def listed (L : Ledger) (t : Triple) : Bool :=
  orders.any fun ij => L.any fun e => e.1 == raw (NonErase.normalize (table t) ij)

def coversAt (L : Ledger) (v : Vector) : Bool := (tables v).all (listed L)
def covers (L : Ledger) : Bool := weights.all (coversAt L)

variable {L : Ledger} {P : Rules}
theorem listed_sound (sound : ∀ {t c}, (t,c) ∈ L → HasClass (table t) c)
    (h : listed L (raw P) = true) : ∃ c, HasClass P c := by
  obtain ⟨ij,_,he⟩ := List.any_eq_true.mp h
  obtain ⟨⟨t,c⟩,ht,heq⟩ := List.any_eq_true.mp he
  have e : t = raw (NonErase.normalize (table (raw P)) ij) := beq_iff_eq.mp heq
  have hh := sound ht
  rw [e,raw_spec,raw_spec] at hh
  exact ⟨c,NonErase.normalize_back (t := ij) hh⟩

theorem covers_sound (sound : ∀ {t c}, (t,c) ∈ L → HasClass (table t) c)
    (checked : covers L = true) (h : Decision.Residual P) (hc : connected P = true) :
    ∃ c, HasClass P c := by
  obtain ⟨i,j,v,hv,ht⟩ := finite h hc
  obtain ⟨c,he⟩ := listed_sound sound
    (List.all_eq_true.mp (List.all_eq_true.mp checked v hv) _ ht)
  exact ⟨c,NonErase.normalize_back (t := (i,j)) he⟩

end ClockSpectra.WeightList

namespace ClockSpectra.WeightList
open Profile Pump Decision

def lookup (L : Ledger) (P : Rules) : Option Label :=
  (L.find? fun e => e.1 == raw P).map Prod.snd

theorem lookup_sound {L : Ledger} (sound : ∀ {t c}, (t,c) ∈ L → HasClass (table t) c)
    {P : Rules} {c : Label} (h : lookup L P = some c) : HasClass P c := by
  obtain ⟨⟨t,d⟩,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := List.find?_some ht
  have he : t = raw P := beq_iff_eq.mp hs
  have hh := sound (List.mem_of_find?_eq_some ht)
  rw [he,raw_spec] at hh
  exact hh

def stage {L : Ledger} (sound : ∀ {t c}, (t,c) ∈ L → HasClass (table t) c) :
    Stage := ⟨lookup L,lookup_sound sound⟩

theorem stage_complete {L : Ledger} (sound : ∀ {t c}, (t,c) ∈ L → HasClass (table t) c)
    (checked : covers L = true) {P : Rules} (h : Residual P) (hc : connected P = true) :
    (stage sound).renamed.renamed.run P ≠ none := by
  intro hn
  obtain ⟨i,j,v,hv,ht⟩ := finite h hc
  have hl : listed L (raw (NonErase.normalize P (i,j))) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked v hv) _ ht
  obtain ⟨⟨u,v⟩,_,he⟩ := List.any_eq_true.mp hl
  obtain ⟨e,hm,heq⟩ := List.any_eq_true.mp he
  rw [raw_spec] at heq
  have ha := renamed_none (renamed_none hn i j) u v
  unfold stage at ha
  change lookup L _ = none at ha
  have hf := List.find?_eq_none.mp (Option.map_eq_none_iff.mp ha) e hm
  exact hf heq

end ClockSpectra.WeightList
