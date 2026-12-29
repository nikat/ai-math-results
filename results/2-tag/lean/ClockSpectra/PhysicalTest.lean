import ClockSpectra.PumpList
import ClockSpectra.ConstantRay
import ClockSpectra.Physical

/-! A single mask separates the proposed class from all proper subclasses. -/
namespace ClockSpectra.Pump
open Profile Window

structure Positive where
  rules : Triple
  label : Label
  start : W
  graph : Graph
  group : Orbit
  ray : Option Ray

def extra (P : Rules) (t : Tail) : Option Ray → Bool
  | none => false
  | some r => decide (t = flat) && r.check P

def Positive.check (p : Positive) : Bool :=
  let P := table p.rules
  decide (p.label ∈ [Label.II,.III,.V,.VII]) &&
    closed P p.graph && decide ((p.start,probe p.label) ∈ p.graph) &&
    closedGroup P p.group &&
    (probes p.label).all fun t =>
      decide (translation p.group.depth t ∉ p.group.nodes) || extra P t p.ray

theorem Positive.sound {p : Positive} (h : p.check = true) :
    HasClass (table p.rules) p.label := by
  simp only [Positive.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hc,h1⟩,h2⟩,hg⟩,hn⟩ := h
  apply pin hc ⟨_,witness h1 h2⟩
  intro t ht
  rcases hn _ ht with h|h
  · exact group_sound hg h
  · cases hh : p.ray <;> rw [hh] at h <;> simp only [extra,Bool.and_eq_true,decide_eq_true_eq] at h
    · contradiction
    · rw [h.1];exact Ray.sound h.2

end ClockSpectra.Pump
