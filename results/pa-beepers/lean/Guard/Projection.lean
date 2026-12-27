import Guard.Trajectory

/-!
State 25 duplicates the outgoing row of state 23. The only incoming
arm to 25 is (22, false). Checking all 52 arms gives a projection of runs
which preserves the tape and head and identifies the events at every t.
Adapted from Mira-Cult, Machine27StairState.lean and SharedBridge.lean.
-/

set_option autoImplicit false

namespace Guard

open BeeperPA
open BeeperPA.Spec

def qBeep : Nat := 25

abbrev IsTotalMachine (M : Spec.Machine) : Prop :=
  M.entry < M.table.length ∧
  ∀ i : Fin M.table.length,
    (∃ q0 < M.table.length, (M.table[i.val]'i.isLt).1.next = some q0) ∧
    (∃ q1 < M.table.length, (M.table[i.val]'i.isLt).2.next = some q1)

theorem lookupRow_getElem {T : Table} (i : Nat) (hi : i < T.length) :
    lookupRow T i = some (T[i]'hi) := by
  induction T generalizing i with
  | nil => nomatch hi
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
      exact ih j hj

theorem step_some_eq (M : Spec.Machine) (c : Spec.Config) (q : Nat)
    (hst : c.state = some q) (r : Trans × Trans) (hlook : lookupRow M.table q = some r) :
    Spec.step M c =
      let tr := if c.tape c.head then r.2 else r.1
      { state := tr.next, head := tr.dir.stepHead c.head,
        tape := fun p => if p = c.head then tr.write else c.tape p } := by
  rcases c with ⟨st, hd, tp⟩
  dsimp only at hst
  subst hst
  dsimp only [Spec.step]
  rw [hlook]

private def arm (M : Spec.Machine) (q : Fin M.table.length) (bit : Bool) : Spec.Trans :=
  if bit then M.table[q.val].2 else M.table[q.val].1

private theorem total_of_arms (M : Spec.Machine) (hEntry : M.entry < M.table.length)
    (targets : ∀ (q : Fin M.table.length) (bit : Bool), ∃ next : Fin M.table.length,
      (arm M q bit).next = some next.val) : IsTotalMachine M := by
  refine ⟨hEntry, fun q => ?_⟩
  obtain ⟨i, hi⟩ := targets q false
  obtain ⟨j, hj⟩ := targets q true
  exact ⟨⟨i.val, i.isLt, hi⟩, ⟨j.val, j.isLt, hj⟩⟩

theorem total25 : IsTotalMachine M25 := total_of_arms _ (by decide) (by decide)
theorem total26 : IsTotalMachine M26 := total_of_arms _ (by decide) (by decide)

private theorem valid_state (M : Spec.Machine) (ht : IsTotalMachine M) (t : Nat) :
    ∃ q : Fin M.table.length, (Spec.run M t).state = some q.val := by
  induction t with
  | zero => exact ⟨⟨M.entry, ht.1⟩, rfl⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨⟨i, hi, h0⟩, ⟨j, hj, h1⟩⟩ := ht.2 q
    rw [Spec.run, step_some_eq _ _ _ hq _ (lookupRow_getElem _ q.isLt)]
    cases (Spec.run M t).tape (Spec.run M t).head
    · exact ⟨⟨i,hi⟩, h0⟩
    · exact ⟨⟨j,hj⟩, h1⟩

def sourceState (q : Nat) : Nat := if q = qBeep then 23 else q

def project (c : Spec.Config) : Spec.Config :=
  { c with state := c.state.map sourceState }

private def sourceRow (q : Fin 26) : Fin 25 :=
  ⟨sourceState q.val, by
    have h := q.isLt
    unfold sourceState qBeep
    split <;> omega⟩

private theorem arms_agree : ∀ (q : Fin 26) (bit : Bool),
    let tr := arm M26 q bit
    arm M25 (sourceRow q) bit = { tr with next := tr.next.map sourceState } ∧
      (tr.next = some qBeep ↔ sourceState q.val = qMark25 ∧ bit = symMark25) := by
  decide

private theorem step_agrees (c : Spec.Config) (q : Fin 26) (hq : c.state = some q.val) :
    project (Spec.step M26 c) = Spec.step M25 (project c) ∧
    ((Spec.step M26 c).state = some qBeep ↔
      (project c).state = some qMark25 ∧ c.tape c.head = symMark25) := by
  let b := c.tape c.head
  let act (tr : Spec.Trans) : Spec.Config :=
    ⟨tr.next, tr.dir.stepHead c.head, fun p => if p = c.head then tr.write else c.tape p⟩
  have hp : (project c).state = some (sourceRow q).val := by simp [project, hq, sourceRow]
  have hs : Spec.step M26 c = act (arm M26 q b) :=
    step_some_eq _ _ _ hq _ (lookupRow_getElem _ q.isLt)
  have ho : Spec.step M25 (project c) = act (arm M25 (sourceRow q) b) :=
    step_some_eq _ _ _ hp _ (lookupRow_getElem _ (sourceRow q).isLt)
  obtain ⟨ha, hb⟩ := arms_agree q b
  rw [hs, ho, ha, hp, Option.some.injEq]
  exact ⟨rfl, hb⟩

private theorem run_state (t : Nat) : ∃ q : Fin 26, (Spec.run M26 t).state = some q.val :=
  valid_state M26 total26 t

theorem project_run (t : Nat) : project (Spec.run M26 t) = Spec.run M25 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨q, hq⟩ := run_state t
    exact (step_agrees _ q hq).1.trans (congrArg (Spec.step M25) ih)

theorem beepAt_iff_marked (t : Nat) :
    Spec.BeepAt M26 qBeep t ↔ MarkedBeepAt M25 qMark25 symMark25 t := by
  obtain ⟨q, hq⟩ := run_state t
  unfold MarkedBeepAt
  rw [← project_run t]
  exact (step_agrees _ q hq).2

noncomputable def sim26 : Worm.SimulatesPaddedWorm M26 qBeep where
  tDisp := sim25.tDisp
  U := sim25.U
  initSeed := sim25.initSeed
  initPad := sim25.initPad
  hInitSeed := sim25.hInitSeed
  hInitWorm := sim25.hInitWorm
  C_step := sim25.C_step
  d_step := sim25.d_step
  hStepTime := sim25.hStepTime
  hPos j h := by
    obtain ⟨hquiet, hnext⟩ := sim25.hPos j h
    exact ⟨fun t lo hi hb => hquiet t lo hi ((beepAt_iff_marked t).mp hb), hnext⟩
  hRestart j h := by
    obtain ⟨⟨t, lo, hi, hb⟩, hlen, hnext⟩ := sim25.hRestart j h
    exact ⟨⟨t, lo, hi, (beepAt_iff_marked t).mpr hb⟩, hlen, hnext⟩

end Guard
