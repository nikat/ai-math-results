import MSSC.ScoreRun

/-! Lift the reader contracts over the loop registers used by the
deterministic scan. The weight and modulus belong to the outer stage. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

variable {v₀ : Mem} {flag : Bool}

theorem control_quiet (quiet : Quiet R) : Quiet (Exact.control R) := by
  intro i hi
  rcases hi with h | h
  · exact quiet i h
  · omega

theorem Reader.control (job : Reader c flag P Q H W T R s) (anc : Anchor R s v) :
    Reader c flag P Q H W T (Exact.control R) v := by
  intro m entry zero one mod size
  have same : Anchor R s m := fun i hi => (entry _ (.inl hi)).trans (anc _ hi)
  obtain ⟨t,l,time,ev,z,o,cnt,cap,x,fr⟩ := job m same zero one mod size
  refine ⟨_,_,time,ev,z,o,cnt,cap,x,?_⟩
  intro i hi
  apply fr
  rcases hi with (hi|hi) | hi
  · exact .inl hi
  · exact .inr (.inr (.inr (by omega)))
  · exact .inr hi

theorem Readers.control (jobs : Readers reader Q H W T R s ps) (anc : Anchor R s v) :
    Readers reader Q H W T (Exact.control R) v ps := by
  induction ps with
  | nil => trivial
  | cons P ps ih => exact ⟨jobs.1.control anc,ih jobs.2⟩

structure Fixed (R : Nat → Prop) (s : Mem) (d D A G : Nat) : Prop where
  quiet : Quiet R
  static : ∀ i, R i → i < 58 ∨ 63 < i
  needed : ∀ i, i = 49 ∨ i = d-4 ∨ i = d-5 ∨ i = d-6 → R i
  ptr : s 49 = d
  denom : s (d-4) = D
  allow : s (d-5) = A
  cap : s (d-6) = G

theorem Fixed.header (fixed : Fixed R s d D A N)
    (regs : Exact.Registers B u M Q v) (fr : Exact.Preserve R s v) :
    let w := write v 50 (limit (B*u))
    Anchor R s w ∧ Header w d D A M u Q N ∧ (∀ i, inputs d i → Exact.control R i) := by
  dsimp only
  have anc : Anchor R s (write v 50 (limit (B*u))) := by
    intro i hi
    have := fixed.quiet i hi
    have safe := fixed.static i hi
    exact (write_other (by omega : i ≠ 50) _ _).trans (fr i hi (by omega) (by omega) (by omega))
  refine ⟨anc,⟨(anc _ (fixed.needed _ (by omega))).trans fixed.ptr,
    (write_other (by decide : 61 ≠ 50) _ _).trans regs.denominator,
    (write_other (by decide : 58 ≠ 50) _ _).trans regs.step,
    (write_other (by decide : 60 ≠ 50) _ _).trans regs.modulus,
    (anc _ (fixed.needed _ (by omega))).trans fixed.denom,
    (anc _ (fixed.needed _ (by omega))).trans fixed.allow,
    (anc _ (fixed.needed _ (by omega))).trans fixed.cap⟩,?_⟩
  intro i hi
  unfold inputs at hi
  by_cases ctl : 56 ≤ i ∧ i ≤ 61
  · exact .inr ctl
  · exact .inl (fixed.needed _ (by omega))

end MSSC.RAM.Flow.ScoreK
