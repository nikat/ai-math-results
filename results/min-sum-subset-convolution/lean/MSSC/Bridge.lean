import MSSC.Machine
import MSSC.Pipeline
import MSSC.Schedule

/-! Reduction to counts of instructions and address space. No flag or cell
witnesses appear in the machine-side implementation goal. -/
namespace MSSC.RAM

theorem execute_width (s : State) (op : Op) : s.width ≤ (execute s op).width := by
  cases op <;> simp [execute, put, touch] <;> omega

theorem width_mono (p : Program) (s : State) : s.width ≤ (step p s).width := by
  unfold step
  split
  · exact Nat.le_refl _
  · exact execute_width _ _

theorem step_time (p : Program) (s : State) :
    (step p s).elapsed ≤ s.elapsed + (step p s).width ^ 2 := by
  unfold step
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem time_from_steps (p : Program) (s : State) (k : Nat) :
    (run p s k).elapsed ≤ s.elapsed + k * (run p s k).width^2 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, Nat.succ_mul, ← Nat.add_assoc]
    refine Nat.le_trans (step_time _ _) (Nat.add_le_add_right ?_ _)
    exact Nat.le_trans ih (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_mono p _) 2)) _)

theorem run_split (p : Program) (s : State) (a b : Nat) :
    run p s (a+b) = run p (run p s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, run, ih, run]

/-- No certificate in this statement. The caps are exactly the original
ones for each input, including the same loss. -/
def DirectCost : Prop :=
  ∃ (p : Program) (d K : Nat), ∀ (n β : Nat) (f g : Table n),
    Bounded β f → Bounded β g → ∃ (steps loss : Nat),
      let t := run p (initial n β f g) steps
      t.halted = true ∧ Convolution f g (output n t) ∧
      loss * 3000000 ≤ n + K ∧
      t.elapsed ≤ (n+β+2)^d * 2^(1484514*n/1000000 + loss) ∧
      space t ≤ (n+β+2)^d * 2^(1371800*n/1000000 + loss)

theorem direct_iff_backend : DirectCost ↔ MixedBackend := by
  constructor
  · rintro ⟨p,d,K,ok⟩
    refine ⟨p,d,K,?_⟩
    intro n β f g hf hg
    obtain ⟨steps,loss,halt,answer,cost⟩ := ok n β f g hf hg
    obtain ⟨z,o,eq,cert⟩ := (Mixed.certificate_iff β f g _ hf hg).mpr answer
    exact ⟨steps,z,o,loss,halt,eq,cert,cost⟩
  · rintro ⟨p,d,K,ok⟩
    refine ⟨p,d,K,?_⟩
    intro n β f g hf hg
    obtain ⟨steps,z,o,loss,halt,eq,cert,cost⟩ := ok n β f g hf hg
    exact ⟨steps,loss,halt,(Mixed.certificate_iff β f g _ hf hg).mp ⟨z,o,eq,cert⟩,cost⟩

private theorem promote {m x w d a t : Nat}
    (wx : w ≤ m^a) (hx : x ≤ m^d * 2^t) :
    x * w^2 ≤ m^(d+a*2) * 2^t ∧ x * w ≤ m^(d+a*2) * 2^t := by
  have h : x * w^2 ≤ m^(d+a*2) * 2^t := by
    refine Nat.le_trans (Nat.mul_le_mul hx (Nat.pow_le_pow_left wx 2)) ?_
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.le_of_eq (by ac_rfl)
  refine ⟨h, Nat.le_trans (Nat.mul_le_mul_left x ?_) h⟩
  cases w with
  | zero => exact Nat.zero_le _
  | succ w =>
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm)
      (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 2))

/-- An implementation can produce any correct convolution. It suffices to
bound instruction counts, the high-water mark and running maximum width.
The phase entries bound steps and cells, before charging word lengths. -/
def ByPhases : Prop :=
  ∃ (p : Program) (d r w : Nat) (e v : Nat → Nat),
    Schedule.Sublinear e ∧ Schedule.Sublinear v ∧
    ∀ (n β : Nat) (f g : Table n), Bounded β f → Bounded β g →
    ∃ (steps : Nat) (stages : List (Nat × Nat)),
      let t := run p (initial n β f g) steps
      t.halted = true ∧ Convolution f g (output n t) ∧ t.width ≤ (n+β+2)^w ∧
      Schedule.Accounts n β d r (e n) (v n) steps t.high stages

theorem backend_of_phases (program : ByPhases) : MixedBackend := by
  obtain ⟨p,d,r,w,e,v,he,hv,valid⟩ := program
  obtain ⟨K,caps⟩ := Schedule.scheduleCaps he hv
  apply direct_iff_backend.mp
  refine ⟨p,d+r+w*2,K,?_⟩
  intro n β f g hf hg
  obtain ⟨steps,stages,stop,answer,width,accounts⟩ := valid n β f g hf hg
  obtain ⟨loss,time,mem⟩ := caps n β d r steps _ stages accounts
  refine ⟨steps,e n+v n,stop,answer,loss,?_,(promote width mem).2⟩
  have total := time_from_steps p (initial n β f g) steps
  rw [show (initial n β f g).elapsed = 0 from rfl, Nat.zero_add] at total
  exact Nat.le_trans total (promote width time).1

theorem headline_of_phases (program : ByPhases) : MainClaim :=
  main_of_backend (backend_of_phases program)

end MSSC.RAM
