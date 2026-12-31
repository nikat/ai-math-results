import MSSC.ExactAverage
import MSSC.JointSequence

/-! Score each trial against the original pools by testing a single
modulus. The retained denominator stays constant when dropping a pool. -/
namespace MSSC.ExactFilter
open Joint

def count (Q : Nat) (P : Pool) := (P.events.filter (keep Q)).length

def sieve (Q : Nat) (ps : List Pool) :=
  ps.map fun P => { P with events := P.events.filter (keep Q) }

theorem mass_sieve (D Q : Nat) (ps : List Pool) :
    mass D (sieve Q ps) = value Q (flatten D ps) := by
  rw [mass,flatten,sieve,List.flatMap_map,value,flatten,List.filter_flatMap]
  simp only [poolEvents,List.filter_map]
  rfl

theorem redact_sieve (Q : Nat) (ps : List Pool) :
    redact (sieve Q ps) = sieve Q (redact ps) := by
  simp only [sieve,redact,List.map_map,Function.comp_def,List.filter_filter,Bool.and_comm]

structure Bound (D B A m Q : Nat) (ps : List Pool) : Prop where
  pos : 0 < D
  fits : Compatible D ps
  small : SmallPools B ps
  bound : m * value Q (flatten D (redact ps)) ≤ D * A

variable {D B A m Q q u : Nat} {ps qs : List Pool}

theorem initial_bound (h : ∀ P ∈ ps, P.events.length ≤ P.cap) (small : SmallPools B ps) :
    Bound (common ps) B ps.length 1 1 ps := by
  have start := Joint.initial h small
  refine ⟨start.pos,start.fits,small,?_⟩
  have all (xs : List Select.Event) : xs.filter (keep 1) = xs :=
    List.filter_eq_self.mpr (by intro e _; simp [keep,hit])
  rw [value,all]
  exact start.bound

theorem Bound.sieved (h : Bound D B A m Q ps) : Invariant D B A m (sieve Q ps) := by
  refine ⟨h.pos,?_,?_,?_⟩
  · intro P hp
    obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨Nat.le_trans (List.length_filter_le ..) (h.fits R hr).1,(h.fits R hr).2⟩
  · intro P hp e he
    obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hp
    exact h.small R hr e (List.mem_filter.mp he).1
  · rw [redact_sieve,mass_sieve]
    exact h.bound

theorem Bound.report (h : Bound D B A m Q ps) {P : Pool} (hp : P ∈ ps) (moving : Moving P) :
    m * count Q P ≤ A * P.cap := by
  have mem : {P with events := P.events.filter (keep Q)} ∈ sieve Q ps :=
    List.mem_map.mpr ⟨P,hp,rfl⟩
  have mov : Moving {P with events := P.events.filter (keep Q)} :=
    fun e he => moving e (List.mem_filter.mp he).1
  exact h.sieved.bound_one (mov.mem_redact mem)

theorem Bound.genuine (h : Bound D B A m Q ps) {g : Pool} (hg : g ∈ ps) :
    m * ((g.events.filter (keep Q)).filter bad).length ≤ A * g.cap := by
  have mem : {g with events := g.events.filter (keep Q)} ∈ sieve Q ps :=
    List.mem_map.mpr ⟨g,hg,rfl⟩
  exact h.sieved.bound_one (List.mem_map.mpr ⟨_,mem,rfl⟩)

theorem Bound.step (h : Bound D B A m Q ps)
    (good : u * value (Q*q) (flatten D (redact ps)) ≤ value Q (flatten D (redact ps))) :
    Bound D B A (m*u) (Q*q) ps := by
  refine ⟨h.pos,h.fits,h.small,?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left m good) h.bound

theorem Bound.sublist (h : Bound D B A m Q ps) (sub : qs.Sublist ps) :
    Bound D B A m Q qs := by
  refine ⟨h.pos,h.fits.sublist sub,h.small.sublist sub,?_⟩
  rw [←mass_sieve,←redact_sieve]
  exact (h.sieved.sublist (sub.map _)).bound

end MSSC.ExactFilter
