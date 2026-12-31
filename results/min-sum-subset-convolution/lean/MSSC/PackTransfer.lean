import MSSC.PackRange

/-! Transfer to the exact decimal budgets on the original finite
program. In the two outer regimes the middle command can be replaced
by direct counting. No setup, array, or space premise is needed. -/
namespace MSSC.Edition2
open RAM RAM.Flow

def Allowance (e : Nat → Nat) := ∃ K, ∀ n, rateUnit * e n ≤ n + K

theorem Allowance.of_sublinear {e : Nat → Nat} (h : Schedule.Sublinear e) :
    Allowance e := loss_bound h

theorem Allowance.half {e : Nat → Nat} (h : Schedule.Sublinear e) :
    Allowance (fun n => n/(2*rateUnit) + e n) := by
  obtain ⟨K,le⟩ := loss_bound (h.scale 2)
  refine ⟨K,?_⟩
  intro n
  have part := Nat.mul_div_le n (2*rateUnit)
  have tail := le n
  dsimp only at *
  rw [Nat.mul_add]
  unfold rateUnit at *
  omega

def Middle (B : Design) :=
  ∃ (c : Cmd) (k d w : Nat) (e : Nat → Nat), Allowance e ∧
    ∀ (n β : Nat) (f g : Table n), Bounded β f → Bounded β g →
      Hybrid.Gap k n β → PassAt B d w (e n) c β f g

theorem bound_of_middle {B : Design} (valid : B ∈ designs) (mid : Middle B) :
    Bound B := by
  obtain ⟨c,k,d,w,e,small,pass⟩ := mid
  obtain ⟨K,loss⟩ := small
  obtain ⟨time,mem⟩ := checked_designs B valid
  refine ⟨Walk.program (Hybrid.code k c),2^K,Hybrid.degree d w k,?_⟩
  intro n β f g hf hg
  obtain ⟨l,stop,ok,T,S⟩ := run_of_middle B valid hf hg (pass n β f g hf hg)
  rw [Nat.mul_comm (2^K)]
  exact ⟨l,stop,ok,time.absorb (loss n) T,mem.absorb (loss n) S⟩

/-- There is a specific program working on all original signed arrays in
either outer regime. The degree of its polynomial is uniform in the
design and depends only on the width threshold. -/
theorem run_outer (k : Nat) (B : Design) (valid : B ∈ designs)
    (n β : Nat) (f g : Table n) (hf : Bounded β f) (hg : Bounded β g)
    (regime : 1000000*β ≤ 242257*n ∨ 2^n ≤ (n+β+2)^k) :
    ∃ l, let t := run (Walk.program (Hybrid.code k Walk.direct)) (initial n β f g) l
         t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed * timeUnit^n ≤ (n+β+2)^Hybrid.degree 0 0 k * B.time^n ∧
           space t * spaceUnit^n ≤ (n+β+2)^Hybrid.degree 0 0 k * B.space^n := by
  have vac : Hybrid.Gap k n β → PassAt B 0 0 0 Walk.direct β f g := by
    unfold Hybrid.Gap
    omega
  obtain ⟨l,stop,ok,T,S⟩ := run_of_middle B valid hf hg vac
  obtain ⟨time,mem⟩ := checked_designs B valid
  have none : rateUnit * 0 ≤ n + 0 := by simp
  exact ⟨l,stop,ok,by simpa using time.absorb none T,by simpa using mem.absorb none S⟩

end MSSC.Edition2
