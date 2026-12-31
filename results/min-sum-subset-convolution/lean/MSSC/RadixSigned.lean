import MSSC.RadixPass
import MSSC.RadixRates

/-! The packed algorithm solves every input. The time and space
exponents below give the original bounds on a linear range of β. -/
namespace MSSC.RAM.Flow.Radix
variable {n β : Nat} {f g : Table n}

theorem signed_run (hf : Bounded β f) (hg : Bounded β g) :
    ∃ l, let t := run packedProgram (initial n β f g) l
         t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed ≤ (n+β+2)^80 * 2^(n+2*β) ∧
           space t ≤ (n+β+2)^80 * 2^(n+β) := by
  obtain ⟨l,le,halt,out,time,_,_,mem⟩ := packed_run hf hg
  obtain ⟨a,b⟩ := run_rates n β _ _ (pass_time n β) (word_cap n β)
  exact ⟨l,halt,out,Nat.le_trans time (Nat.le_trans (Nat.mul_le_mul_right _ le) a),
    Nat.le_trans mem b⟩

theorem small_backend (small : 1000000*β ≤ 242257*n)
    (hf : Bounded β f) (hg : Bounded β g) :
    ∃ (l : Nat) (z o : Flags n), let t := run packedProgram (initial n β f g) l
      t.halted = true ∧ output n t = recover β z o ∧ Certified β f g z o ∧
      t.elapsed ≤ (n+β+2)^80 * 2^(1484514*n/1000000) ∧
      space t ≤ (n+β+2)^80 * 2^(1371800*n/1000000) := by
  obtain ⟨l,le,halt,out,time,_,_,mem⟩ := packed_run hf hg
  obtain ⟨z,o,eq,cert⟩ := (Mixed.certificate_iff β f g _ hf hg).mpr out
  obtain ⟨a,b⟩ := small_rates n β _ _ (pass_time n β) (word_cap n β) small
  exact ⟨l,z,o,halt,eq,cert,Nat.le_trans time (Nat.le_trans (Nat.mul_le_mul_right _ le) a),
    Nat.le_trans mem b⟩

theorem small_signed (small : 1000000*β ≤ 242257*n)
    (hf : Bounded β f) (hg : Bounded β g) :
    ∃ l, let t := run packedProgram (initial n β f g) l
         t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed * 100000^n ≤ (n+β+2)^80 * 279823^n ∧
           space t * 1000^n ≤ (n+β+2)^80 * 2588^n := by
  obtain ⟨l,z,o,halt,eq,cert,time,mem⟩ := small_backend small hf hg
  have rates := absorb (n:=n) (K:=0) (loss:=0) (P:=(n+β+2)^80) (Nat.zero_le _) time mem
  simp only [Nat.pow_zero,Nat.mul_one] at rates
  refine ⟨l,halt,?_,rates⟩
  rw [eq]
  exact certifiedConvolution hf hg cert

end MSSC.RAM.Flow.Radix
