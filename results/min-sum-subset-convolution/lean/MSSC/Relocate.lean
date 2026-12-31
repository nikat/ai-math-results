import MSSC.LinkCounts

/-! Moving a stand-alone RAM program into a larger one. The code may use
absolute jumps. We translate every target, including the return address
just past the last instruction, and keep every data address unchanged. -/
namespace MSSC.RAM

def shiftPC (d : Nat) (s : State) : State := { s with pc := d + s.pc }

private def relocateOp (d : Nat) : Op → Op
  | .jumpLE i t => .jumpLE i (d+t)
  | op => op

def relocate (d : Nat) (core : Program) : Program := core.map (relocateOp d)

@[simp] theorem relocate_length (d : Nat) (core : Program) :
    (relocate d core).length = core.length := List.length_map _

private theorem execute_relocate (d : Nat) (s : State) (op : Op) :
    execute (shiftPC d s) (relocateOp d op) = shiftPC d (execute s op) := by
  cases op <;> try rfl
  case jumpLE i t =>
    by_cases h : s.mem i ≤ 0 <;> simp [execute, relocateOp, shiftPC, touch, h, Nat.add_assoc]

private theorem relocated_fetch {p core : Program} {d i : Nat}
    (code : Contains p d (relocate d core)) (hi : i < core.length) :
    p.getD (d+i) .stop = relocateOp d (core.getD i .stop) := by
  rw [code i (by simpa using hi)]
  simp [relocate, List.getD, List.getElem?_eq_getElem hi]

private theorem step_relocate {p core : Program} {d : Nat} {s : State}
    (code : Contains p d (relocate d core)) (hi : s.pc < core.length) :
    step p (shiftPC d s) = shiftPC d (step core s) := by
  cases h : s.halted with
  | true => simp [step, shiftPC, h]
  | false =>
    simp only [step, show (shiftPC d s).halted = false from h, h, Bool.false_eq_true, ↓reduceIte,
      show (shiftPC d s).pc = d+s.pc from rfl, relocated_fetch code hi, execute_relocate]
    rfl

/-- All instructions fetched up to a live return were inside the core.
The return itself may point outside the core, where the caller can resume. -/
theorem run_relocate {p core : Program} {d : Nat} {s : State} {k : Nat}
    (code : Contains p d (relocate d core)) (live : (run core s k).halted = false) :
    run p (shiftPC d s) k = shiftPC d (run core s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := run core s k
    change (step core a).halted = false at live
    have alive : a.halted = false := by
      cases h : a.halted with
      | false => rfl
      | true => simp [step, h] at live
    have inside : a.pc < core.length := by
      apply Classical.byContradiction
      intro bad
      have out : core.getD a.pc .stop = .stop := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt bad)]
      simp only [step, alive, Bool.false_eq_true, ↓reduceIte, out, execute] at live
      contradiction
    rw [run, ih alive]
    exact step_relocate code inside

private theorem execute_elapsed_add (s : State) (op : Op) (δ : Nat) :
    execute {s with elapsed := s.elapsed + δ} op =
      {execute s op with elapsed := (execute s op).elapsed + δ} := by
  cases op <;> rfl

private theorem step_elapsed_add (p : Program) (s : State) (δ : Nat) :
    step p {s with elapsed := s.elapsed + δ} =
      {step p s with elapsed := (step p s).elapsed + δ} := by
  by_cases h : s.halted = true
  · simp [step,h]
  · let op := p.getD s.pc .stop
    let u := {s with elapsed := s.elapsed + δ}
    unfold step
    rw [ite_eq_right (show ¬ u.halted = true from h), ite_eq_right h]
    change {execute u op with elapsed := (s.elapsed + δ) + (execute u op).width ^ 2} =
      {execute s op with elapsed := (s.elapsed + (execute s op).width ^ 2) + δ}
    rw [show execute u op = _ from execute_elapsed_add s op δ]
    simp [Nat.add_right_comm]

/-- Time already paid for dispatch is preserved exactly through any run. -/
theorem run_elapsed_add (p : Program) (s : State) (δ k : Nat) :
    run p {s with elapsed := s.elapsed + δ} k =
      {run p s k with elapsed := (run p s k).elapsed + δ} := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih, step_elapsed_add, run]

end MSSC.RAM
