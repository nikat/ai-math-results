import MSSC.CountCode

/-! Linking a stand-alone counting program to the verified final passes.
An earlier read beyond the code would have halted the stand-alone machine.
Reaching the boundary live therefore suffices to justify the link. -/
namespace MSSC.RAM
open Mixed
variable {n β : Nat} {f g : Table n}

theorem run_append_live (core tail : Program) (s : State) (k : Nat)
    (live : (run core s k).halted = false) :
    run (core ++ tail) s k = run core s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := run core s k
    have alive : a.halted = false := by
      cases h : a.halted with
      | false => rfl
      | true =>
        change (step core a).halted = false at live
        simp [step, h] at live
    have inside : a.pc < core.length := by
      apply Classical.byContradiction
      intro bad
      have out : core.getD a.pc .stop = .stop := by
        simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt bad)]
      change (step core a).halted = false at live
      simp only [step, alive, Bool.false_eq_true, ↓reduceIte, out, execute] at live
      contradiction
    rw [run, ih alive]
    change step (core ++ tail) a = step core a
    simp only [step, List.getD, List.getElem?_append_left inside]

def withCounts (core : Program) := core ++ closeCode core.length

def linked (core : Program) := withOutputLoop (withCounts core)

structure AtCounts (core : Program) (β : Nat) (f g : Table n) (k : Nat) : Prop where
  entry : (run core (initial n β f g) k).pc = core.length
  ready : CountReady (run core (initial n β f g) k) β f g

/-- Exact overhead from the first instruction after the core up to the
entry of the decoder. The core need never execute with the linked tail. -/
theorem AtCounts.close {core : Program} {k : Nat} (h : AtCounts core β f g k)
    (hf : Bounded β f) (hg : Bounded β g) :
    let s := run core (initial n β f g) k
    let t := run (linked core) (initial n β f g) (k + closeSteps n β)
    t.pc = (withCounts core).length ∧ t.high = max s.high (reserveEnd n + 1) ∧
    t.width = s.width ∧ t.elapsed = s.elapsed + closeSteps n β * s.width^2 ∧
    ∀ P : Plan n, Prepared t β (report β f g P) := by
  let s := run core (initial n β f g) k
  have same : run (linked core) (initial n β f g) k = s := by
    unfold linked withOutputLoop withCounts
    rw [List.append_assoc]
    exact run_append_live _ _ _ _ h.ready.live
  have code : Contains (linked core) s.pc (closeCode s.pc) := by
    rw [show s.pc = core.length from h.entry]
    exact contains_append _ _ _
  have all := closeCode_correct code h.ready hf hg (run_width core (initial n β f g) k)
    (run_fits hf hg core k)
  simp only [run_append_steps (linked core) _ k (closeSteps n β), same]
  refine ⟨all.1.trans ?_, all.2⟩
  change s.pc + 40 = _
  rw [show s.pc = core.length from h.entry, withCounts, List.length_append]
  rfl

def tailSteps (n β : Nat) := closeSteps n β + outputSteps n

theorem tailSteps_eq (n β : Nat) :
    tailSteps n β = 24 + 3*(n+β) + 29*2^n := by
  unfold tailSteps outputSteps
  rw [closeSteps_eq]
  omega

/-- Exact additional bit cost, high-water mark and answer for any core
that returns the minimum and two counts at the specified addresses. -/
theorem AtCounts.finish {core : Program} {k : Nat} (h : AtCounts core β f g k)
    (hf : Bounded β f) (hg : Bounded β g) :
    let s := run core (initial n β f g) k
    let t := run (linked core) (initial n β f g) (k + tailSteps n β)
    t.halted = true ∧ Convolution f g (output n t) ∧
    t.elapsed = s.elapsed + tailSteps n β * s.width^2 ∧
    t.high = max s.high (reserveEnd n + 1) ∧ t.width = s.width := by
  let P := simple β f g []
  obtain ⟨pc,hi,wi,time,prepared⟩ := h.close hf hg
  have done := outputLoop_after (withCounts core) (initial n β f g) (k + closeSteps n β)
    pc (prepared P).ready
  simp only [tailSteps, ← Nat.add_assoc k (closeSteps n β) (outputSteps n)]
  refine ⟨done.halt, ?_, done.time.trans ?_, done.high.trans hi, done.width.trans wi⟩
  · rw [linked, done.decoded]
    exact certifiedConvolution hf hg (report_certified β f g P)
  · unfold linked at time wi
    rw [time, wi, Nat.add_mul, Nat.add_assoc]

end MSSC.RAM
