import ClockSpectra.Coupled
import ClockSpectra.TerminalSeparate
import ClockSpectra.CriticalTerminal
import ClockSpectra.EvenDecision
import ClockSpectra.GeneralSame
import ClockSpectra.Costs

/-! The decision procedure with erasure and the exact extremal length. -/
namespace ClockSpectra.Eraser
open Profile

def Budget (P : Rules) (c : Label) : Prop :=
  HasClass P c ∧ ∀ L : Nat, 3 ≤ L → (∀ i, (P i).length ≤ L) →
    ∀ m, spectrum P m → ∃ k, k ≤ max 19 (2*L-3) ∧ ProgramLength P m k

theorem small {P : Rules} {c : Label} (hs : Settled P c 9) : Budget P c := by
  refine ⟨hs.1,fun L _ _ m hm => ?_⟩
  obtain ⟨k,hk,hw⟩ := hs.2 _ ((hs.1 m).mp hm)
  exact ⟨k,by omega,hw⟩

def adder (P : Rules) : Label :=
  match Opposite.analyze P with
  | some c => c
  | none => (Same.analyze P).getD .II

theorem adder_correct (P : Rules) (he : P 2 = []) (hl : 0 ∉ P 1)
    (hu : (P 0).count 0 = 2) (hb : (P 1).count 1 = 1) (ho : parity (P 1) = true) :
    Budget P (adder P) := by
  unfold adder
  cases h : Opposite.analyze P with
  | some c =>
    obtain ⟨hc,ha⟩ := Opposite.analyze_sound h
    refine ⟨hc,fun L hL hp m hm => ?_⟩
    obtain ⟨k,hk,hw⟩ := ha L hL hp m hm
    exact ⟨k,by omega,hw⟩
  | none =>
    have cov : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have low := Geometry.lower_form hl hb
    rcases Geometry.forms hu (Geometry.phase P) with ⟨l,u,g⟩|⟨z,l,m,u,v,g⟩
    · have hr : Opposite.raw P 0 1 2 (Geometry.phase P) l u := ⟨he,ho,low,g⟩
      obtain ⟨_,he'⟩ := Opposite.analyze_complete cov hr
      rw [h] at he'
      contradiction
    · have hr : Same.raw P 0 1 2 (Geometry.phase P) z l m u v := ⟨he,ho,low,g⟩
      obtain ⟨c,he'⟩ := Same.analyze_complete cov hr
      rw [he']
      obtain ⟨hc,ha⟩ := Same.analyze_sound he'
      change Budget P c
      refine ⟨hc,fun L _ _ t ht => ?_⟩
      obtain ⟨k,hk,hw⟩ := ha t ((hc t).mp ht)
      exact ⟨k,by omega,hw⟩

def triangular (P : Rules) : Label :=
  match Terminal.triangular P with
  | some c => c
  | none => if (P 1).count 1 = 0 then CriticalTerminal.classify P
            else if parity (P 1) then adder P else EvenLower.classify P

theorem triangular_correct (P : Rules) (he : P 2 = []) (hl : 0 ∉ P 1) :
    Budget P (triangular P) := by
  unfold triangular
  cases ht : Terminal.triangular P with
  | some c => exact small (Terminal.triangular_sound he hl ht)
  | none =>
    obtain ⟨_,hu,hb⟩ := Terminal.triangular_critical ht
    simp only
    split
    next hz => exact small (CriticalTerminal.settled P he hl hz hu)
    next hn =>
      cases hop : parity (P 1)
      · exact small (EvenLower.settled P he hl (by omega) hu hop)
      · exact adder_correct P he hl hu (by omega) hop


def classify (P : Rules) : Label :=
  if 0 ∉ P 1 then triangular P
  else if 1 ∉ P 0 then triangular (flip P)
  else coupled P

theorem Budget.exchange_back {P : Rules} {i j : Fin 3} {c : Label}
    (h : Budget (exchange P i j) c) : Budget P c := by
  have eq (m) : spectrum (exchange P i j) m ↔ spectrum P m := by
    rw [spectrum_iff_length,spectrum_iff_length]
    simp only [exchange_length]
  refine ⟨fun m => (eq m).symm.trans (h.1 m),fun L hl hp m hm => ?_⟩
  have hc (a) : (exchange P i j a).length ≤ L := by
    rw [exchange,List.length_map]
    exact hp _
  obtain ⟨k,hk,hw⟩ := h.2 L hl hc m ((eq _).mpr hm)
  exact ⟨k,hk,exchange_length.mp hw⟩

theorem classify_correct (P : Rules) (he : P 2 = []) : Budget P (classify P) := by
  unfold classify
  split
  next hl => exact triangular_correct P he hl
  next hh =>
    split
    next h =>
      have hl : 0 ∉ flip P 1 := by
        intro ha
        have hp := List.count_pos_iff.mpr ha
        rw [Profile.flip,count_exchange] at hp
        exact h (List.count_pos_iff.mp hp)
      exact Budget.exchange_back (triangular_correct (flip P) (flip_erases he) hl)
    next h => exact small (coupled_correct P he (Classical.byContradiction h) (Classical.byContradiction hh))

/-- Any designated erasing symbol, including when multiple rules erase. -/
def withEraser (P : Rules) (e : Fin 3) := classify (exchange P e 2)

theorem withEraser_correct (P : Rules) {e : Fin 3} (he : P e = []) :
    Budget P (withEraser P e) := by
  apply Budget.exchange_back (i := e) (j := 2)
  apply classify_correct
  rw [exchange,show transpose e 2 2 = e from (by decide : ∀ x, transpose x 2 2 = x) e,he]
  rfl

end ClockSpectra.Eraser

namespace ClockSpectra.Cost

theorem worst_large (L : Nat) (h : 3 ≤ L) :
    worst L = max 19 (2*L-3) := by
  refine Nat.le_antisymm ?_ (worst_lower L h)
  obtain ⟨P,m,hp,hm⟩ := (worst_spec L).1
  obtain ⟨k,hk,ha⟩ := (Eraser.classify_correct P hp.1).2 L h hp.2 m
    ((spectrum_iff_length ..).mpr ⟨_,hm.1⟩)
  exact Nat.le_trans (hm.2 k ha) hk

/-- The full extremal theorem, with an attained maximum at every cap. -/
theorem exact_costs :
    worst 0 = 1 ∧ worst 1 = 7 ∧ worst 2 = 9 ∧
    ∀ L, 3 ≤ L → worst L = max 19 (2*L-3) :=
  ⟨worst_zero,worst_one,worst_two,worst_large⟩

end ClockSpectra.Cost
