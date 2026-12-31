import MSSC.WalkVisit
import MSSC.WalkReset
import MSSC.WalkBudget
import MSSC.WalkRun

/-! A uniform base case for the mixed program. Enumeration pays for
all ternary cuts and requires no prepared streams or decomposition. -/
namespace MSSC.RAM.Flow.Walk

def direct : Cmd := .seq reset (.seq limit walk)
def directProgram := program direct
def directBound (n β : Nat) := runBound n β (walkBound n)

variable {n β H W : Nat} {f g : Table n}

theorem direct_pass (high : 256*2^n ≤ H) (bits : 2*n+4*β+14 ≤ W) :
    Scale.Pass direct (walkBound n) H W β f g := by
  intro k hk m cur
  obtain ⟨s,l,cost,ev,scaled,z,o,lf,rg,dest,stride,zero⟩ :=
    reset_eval cur high (W:=W) (by omega)
  have ready : Ready β k f g s := ⟨scaled,z,o,lf,rg,dest,stride⟩
  obtain ⟨u,pow,cnt,keep⟩ := limit_eval scaled.arrays.size z o stride high (W:=W) (by omega)
  have rd : Ready β k f g u := ready.frame (fun j hj => by
    have := hj.range
    exact keep _ (by omega) (by omega))
  have flags : FlagsOk β k f g u (3^n) :=
    (FlagsOk.empty zero).frame (fun j hj => keep _ (by omega) (by omega))
  obtain ⟨t,j,cap,run,result⟩ := walk_eval rd hk cnt (Nat.le_refl _) flags high bits
  exact ⟨_,_,by unfold walkBound; omega,ev.seq (pow.seq run),result⟩

/-- The program is fixed before n, β and both input tables are chosen.
The bound includes the last stop and the original bit costs. -/
theorem direct_run (hf : Bounded β f) (hg : Bounded β g) :
    ∃ k, let t := run directProgram (initial n β f g) k
         k ≤ directBound n β ∧ t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed ≤ k*(2*n+4*β+14)^2 ∧ t.high ≤ 256*2^n ∧ t.width ≤ 2*n+4*β+14 ∧
           space t ≤ 256*2^n*(2*n+4*β+14) :=
  run_pass (direct_pass (Nat.le_refl _) (Nat.le_refl _)) hf hg (Nat.le_refl _) (by omega)

theorem directBound_eq (n β : Nat) :
    directBound n β = 11*n+685*β+2996+43*2^n+
      (β+1)*(16*n+8*β+105+48*2^n+3^n*(15*n+33)) := by
  unfold directBound runBound
  rw [tailSteps_eq,Nat.succ_mul β]
  have per : Scale.routeBound n β + walkBound n + Refine.stepWork n =
      16*n+8*β+105+48*2^n+3^n*(15*n+33) := by
    unfold Scale.routeBound walkBound Refine.stepWork
    omega
  rw [per]
  unfold Scale.routeBound walkBound Refine.stepWork Copy.inputBound
  omega

end MSSC.RAM.Flow.Walk
