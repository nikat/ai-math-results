import MSSC.WeightedPool

/-!
For the averaging argument keep only nonzero residuals. An actual trial
can score all events because the discarded equalities pass every choice
and therefore contribute the same integer offset to every score.
-/
namespace MSSC.Joint
open Select

def bad (e : Event) : Bool := decide (e.x + e.y - e.z ≠ 0)

def redact (ps : List Pool) : List Pool :=
  ps.map fun P => {P with events := P.events.filter bad}

def SmallPools (B : Nat) (ps : List Pool) : Prop :=
  ∀ P ∈ ps, ∀ e ∈ P.events, (e.x + e.y - e.z).natAbs < 2^B

variable {B D : Nat} {ps qs : List Pool}

theorem redact_length (ps : List Pool) : (redact ps).length = ps.length := List.length_map _

theorem Compatible.redact (h : Compatible D ps) : Compatible D (redact ps) := by
  intro Q hq
  obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hq
  exact ⟨Nat.le_trans (List.length_filter_le _ _) (h P hp).1, (h P hp).2⟩

theorem SmallPools.screen (h : SmallPools B ps) (p : Nat) (c : Choice) :
    SmallPools B (screen p c ps) := by
  intro Q hq e he
  obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hq
  exact h P hp e (List.mem_filter.mp he).1

theorem SmallPools.sublist (h : SmallPools B ps) (sub : qs.Sublist ps) :
    SmallPools B qs := fun Q hq => h Q (sub.subset hq)

theorem mass_redact_sublist (D : Nat) (sub : qs.Sublist ps) :
    mass D (redact qs) ≤ mass D (redact ps) :=
  mass_sublist D (sub.map _)

theorem redact_screen (p : Nat) (c : Choice) (ps : List Pool) :
    redact (screen p c ps) = screen p c (redact ps) := by
  simp only [redact, screen, List.map_map, Function.comp_def, List.filter_filter, Bool.and_comm]

theorem flatten_redact (D : Nat) (ps : List Pool) :
    flatten D (redact ps) = (flatten D ps).filter bad := by
  rw [flatten, redact, List.flatMap_map, flatten, List.filter_flatMap]
  simp only [poolEvents, List.filter_map]
  rfl

theorem SmallPools.valid (h : SmallPools B ps) (D : Nat) :
    ∀ e ∈ flatten D (redact ps), Small B e := by
  rw [flatten_redact]
  intro e he
  obtain ⟨mem,nz⟩ := List.mem_filter.mp he
  obtain ⟨P,hp,he⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  exact ⟨of_decide_eq_true nz, h P hp u hu⟩

theorem score_offset (D p B : Nat) (ps : List Pool) (hp : 0 < p) :
    ∃ k : Nat, ∀ c ∈ choices p B,
      score p (flatten D ps) c = score p (flatten D (redact ps)) c + k := by
  let xs := flatten D ps
  let equalities := xs.filter fun e => !bad e
  refine ⟨total equalities, ?_⟩
  intro c hc
  have hq := (choice_mem.mp hc).2
  have pass : equalities.filter (hit p c) = equalities := by
    apply List.filter_eq_self.mpr
    intro e he
    have hz := (List.mem_filter.mp he).2
    simp [bad] at hz
    exact decide_eq_true (Filter.noFalseNegative (by omega) (by omega) (by omega))
  have balance := (((List.filter_append_perm bad xs).filter (hit p c)).map Event.weight).sum_nat
  rw [List.filter_append, pass, List.map_append, List.sum_append] at balance
  rw [flatten_redact]
  exact balance.symm

end MSSC.Joint
