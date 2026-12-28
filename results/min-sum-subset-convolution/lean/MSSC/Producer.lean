import MSSC.OutputLoop
import MSSC.Bridge

/-! Link a producer of numeric records to the fixed 19-instruction loop.
Only the work before the loop is charged to the producer. -/
namespace MSSC.RAM
open Mixed

private theorem step_budget {n β d t s : Nat} (ht : n ≤ t)
    (bound : s ≤ (n+β+2)^d * 2^t) :
    s + outputSteps n ≤ (n+β+2)^(d+5) * 2^t := by
  let a := n+β+2
  have a2 : 2 ≤ a := by unfold a; omega
  have pos : 1 ≤ a^d := Nat.pow_pos (by omega)
  have base : 2^n ≤ a^d * 2^t := by
    have h := Nat.mul_le_mul pos (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    rwa [Nat.one_mul] at h
  have pad : 32 ≤ a^5 := Nat.pow_le_pow_left a2 5
  have excess := Nat.mul_le_mul_left (a^d * 2^t) pad
  have positive : 0 < 2^n := Nat.pow_pos (by decide)
  change s ≤ a^d * 2^t at bound
  change s + (18 * 2^n + 1) ≤ a^(d+5) * 2^t
  rw [Nat.pow_add, Nat.mul_right_comm]
  omega

/-- Record interface stated directly in terms of the scan, without
requiring a final output, halting assertion or cell certificate. -/
structure Prepared {n : Nat} (s : State) (β : Nat) (q : Report n) : Prop where
  live : s.halted = false
  room : OutputRoom s n β
  regs : OutputRegisters s n β 0 0
  pref : ∀ i : Index n, s.mem (recordAddr n i.val) = scan q β i
  zero : ∀ i : Index n, s.mem (recordAddr n i.val + 1) = flagInt (q β (scan q β) i).1
  one : ∀ i : Index n, s.mem (recordAddr n i.val + 2) = flagInt (q β (scan q β) i).2

theorem Prepared.ready {n β : Nat} {s : State} {q : Report n}
    (h : Prepared s β q) : OutputReady s β (zeroFlags q) (oneFlags q) :=
  ⟨h.live,h.room,⟨fun i => (h.pref i).trans (scan_eq q i β),h.zero,h.one⟩,h.regs⟩

/-- One prefix program before all input quantifiers. The producer may
choose different covers and coordinates on each instance. Its phase
accounts count instructions and cells, without a bit-width multiplier. -/
def Producer : Prop :=
  ∃ (before : Program) (d r w : Nat) (e v : Nat → Nat),
    Schedule.Sublinear e ∧ Schedule.Sublinear v ∧
    ∀ (n β : Nat) (f g : Table n), Bounded β f → Bounded β g →
    ∃ (steps : Nat) (plan : Plan n) (stages : List (Nat × Nat)),
      let s := run (withOutputLoop before) (initial n β f g) steps
      s.pc = before.length ∧ Prepared s β (report β f g plan) ∧
      s.width ≤ (n+β+2)^w ∧
      Schedule.Accounts n β d r (e n) (v n) steps s.high stages

theorem byPhases_of_producer (producer : Producer) : ByPhases := by
  obtain ⟨before,d,r,w,e,v,he,hv,works⟩ := producer
  refine ⟨withOutputLoop before,d+r+5,0,w,(fun n => e n + v n),
    (fun _ => 0),he.add hv,Schedule.constSublinear 0,?_⟩
  intro n β f g hf hg
  obtain ⟨k,P,stages,entry,prepared,width,charges⟩ := works n β f g hf hg
  let start := initial n β f g
  let s := run (withOutputLoop before) start k
  let t := run (withOutputLoop before) start (k + outputSteps n)
  have done := outputLoop_after before start k entry prepared.ready
  have out : Convolution f g (output n t) := by
    rw [show output n t = _ from done.decoded]
    exact certifiedConvolution hf hg (report_certified β f g P)
  refine ⟨k + outputSteps n, [(k + outputSteps n, t.high)], done.halt, out,
    Nat.le_trans (Nat.le_of_eq done.width) width, ?_⟩
  obtain ⟨ts,ms⟩ := Schedule.aggregate charges
  have under : n ≤ 1484513816*n/1000000000 + (e n + v n) := by omega
  have time := step_budget under ts
  have mem : t.high ≤ (n+β+2)^(d+r+5) *
      2^(1371616630*n/1000000000 + (e n + v n)) := by
    rw [show t.high = s.high from done.high]
    exact Nat.le_trans ms (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega : 0 < n+β+2) (by omega : d ≤ d+r+5))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  refine ⟨by simp, ?_, by simp, ?_⟩
  · exact List.le_max_of_mem (by simp [t,start])
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨time,mem⟩

theorem backend_of_producer (producer : Producer) : MixedBackend :=
  backend_of_phases (byPhases_of_producer producer)

theorem main_of_producer (producer : Producer) : MainClaim :=
  main_of_backend (backend_of_producer producer)

end MSSC.RAM
