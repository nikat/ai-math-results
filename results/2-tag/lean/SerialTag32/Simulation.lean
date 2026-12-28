import SerialTag32.Blocks

/-! Unbounded correspondence between the physical block algorithm and the
literal 2-tag orbit. No syntactic restrictions on clock bits or bank lengths. -/
namespace SerialTag32

structure State where
  flag : Bool
  line : Line
  deriving Repr, DecidableEq

namespace State

def raw (s : State) := work s.flag s.line.cells

/-- None means that the current tick presents the observation frame. -/
def tick (s : State) : Option State :=
  let next := s.line.shift false
  if foldX false s.line.clock then
    let q := next.total false false
    some ⟨q, next.fire false false q⟩
  else if s.flag then none else some ⟨false, next⟩

def result (s : State) := (s.line.shift false).cells

theorem tick_some {s t : State} (e : s.tick = some t) :
    Progress s.raw t.raw := by
  unfold tick at e
  dsimp only at e
  by_cases ha : foldX false s.line.clock = true
  · simp only [ha, ite_true, Option.some.injEq] at e
    subst t
    have h := active s.line.cells s.flag (by rw [Line.clock_end, ha])
    dsimp only at h
    rw [Line.arrange, Line.total_bits, Line.fire_bits] at h
    exact h
  · have hz : foldX false s.line.clock = false := by simp [ha]
    have hf : s.flag = false := by
      cases hh : s.flag <;> simp_all
    simp [hz, hf] at e
    subst t
    have h := idle s.line.cells (by rw [Line.clock_end, hz])
    rw [Line.arrange, Line.unchanged] at h
    unfold raw
    rw [hf]
    exact h

theorem tick_none {s : State} (e : s.tick = none) :
    ∃ xs, Progress s.raw (frame xs) ∧ unmark xs = s.result := by
  have hz : foldX false s.line.clock = false := by
    cases hh : foldX false s.line.clock <;> simp_all [tick]
  have hf : s.flag = true := by
    simpa [tick, hz] using e
  have h := report s.line.cells (by rw [Line.clock_end, hz])
  rw [Line.arrange] at h
  refine ⟨_, ?_, Line.unchanged (s.line.shift false) false⟩
  unfold raw
  rw [hf]
  exact h

/-- Finite block computation with a specified observed result. -/
inductive Emits : State → List Cell → Prop where
  | now {s : State} (h : s.tick = none) : Emits s s.result
  | later {s t : State} {x : List Cell} (h : s.tick = some t) (rest : Emits t x) :
      Emits s x

theorem Emits.progress {s : State} {data : List Cell} (h : Emits s data) :
    ∃ xs, Progress s.raw (frame xs) ∧ unmark xs = data := by
  induction h with
  | now e => exact tick_none e
  | later e _ ih =>
    obtain ⟨xs, j, hx⟩ := ih
    exact ⟨xs, (tick_some e).trans j, hx⟩

theorem emitted {l : Line} {data : List Cell}
    (h : Emits ⟨false,l⟩ data) :
    ∃ t, Finished (input l.cells) data t (t + (2 * data.length + 2)) := by
  obtain ⟨xs, j, rfl⟩ := h.progress
  obtain ⟨t, _, he⟩ := (start l.cells).trans j
  refine ⟨t, ?_⟩
  rw [unmark_length, ← frame_length]
  exact finish_at he

/-- Construct arbitrarily long quiet prefixes, even when tick durations vary. -/
theorem arbitrarily_long (s : Nat → State)
    (d : ∀ i, (s i).tick = some (s (i+1))) (k : Nat) :
    ∃ n, k ≤ n ∧ Quiet n (s 0).raw (s k).raw := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl 0, Quiet.zero _⟩
  | succ k ih =>
    obtain ⟨n, hn, pre⟩ := ih
    obtain ⟨m, hm, post⟩ := tick_some (d k)
    exact ⟨n+m, by omega, pre.trans post⟩

theorem silent {l : Line} (s : Nat → State) (h0 : s 0 = ⟨false,l⟩)
    (d : ∀ i, (s i).tick = some (s (i+1))) :
    Diverges (input l.cells) := by
  intro i
  obtain ⟨n, hn, pre⟩ := arbitrarily_long s d (i+1)
  rw [h0] at pre
  obtain ⟨m, _, first⟩ := start l.cells
  exact (first.trans pre).before i (by omega)

end State
end SerialTag32
