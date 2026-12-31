import MSSC.RadixPrepare
import MSSC.RadixReport
import MSSC.RadixBudget
import MSSC.WalkRun

/-! Complete packed counting pass, followed by all bit rounds.
No bound on the word width is hidden in the algorithm. -/
namespace MSSC.RAM.Flow.Radix

def code := Cmd.seq prepare (.seq contract (scan 44 40 read))

variable {n β k H W : Nat} {m : Mem} {f g : Table n}

theorem code_eval (cur : Scale.Scaled β k f g m)
    (high : 256*2^n ≤ H) (bits : words n k ≤ W) :
    ∃ t l, l ≤ passCost n k ∧ Eval H W code m t l ∧ Refine.Counts W β k f g t := by
  unfold words at bits
  obtain ⟨s,i,le,init,base,pts,first,hx,hy⟩ := prepare_eval cur high bits
  obtain ⟨u,exec,reg,addr,arr,same⟩ := contract_eval base pts hx hy high bits
  have current := scaled_frame first same
  have room := Pack.base_room n
  have far : recordAddr n (2^n) ≤ work n+2^n := by
    unfold recordAddr work Scale.start
    omega
  have last := last_addr n high (W:=W) (by omega)
  have action := read_action current arr far last high bits
  obtain ⟨t,j,cap,ev,_,out,keep⟩ :=
    scan_eval action reg addr.len addr.high addr.tape
      (by decide) (by decide) (by decide) (by decide)
      (last.down (by unfold recordAddr at far; omega))
      (last.down (by omega)) (last.down (by omega))
      (last.down (by unfold recordAddr at *; omega))
  refine ⟨_,_,?_,init.seq (exec.seq ev),report_counts current (by omega) out keep⟩
  have eq : 144*n+48*k+457 =
      2*(48*n+16*k+131) + (48*n+16*k+192+3) := by omega
  unfold passCost
  rw [eq,Nat.mul_add (2^n),Nat.mul_left_comm (2^n) 2]
  unfold charge at le
  omega

theorem radix_pass (high : 256*2^n ≤ H) (bits : words n β ≤ W) :
    Scale.Pass code (passCost n β) H W β f g := by
  intro k hk m cur
  obtain ⟨cap,need⟩ := budget_mono n hk
  obtain ⟨t,l,cost,run,result⟩ := code_eval cur high (Nat.le_trans need bits)
  exact ⟨t,l,Nat.le_trans cost cap,run,result⟩

def packedWidth (n β : Nat) := max (n+4*β+14) (words n β)
def packedProgram := Walk.program code
def packedBound (n β : Nat) := Walk.runBound n β (passCost n β)

theorem packed_run (hf : Bounded β f) (hg : Bounded β g) :
    ∃ l, let t := run packedProgram (initial n β f g) l
         l ≤ packedBound n β ∧ t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed ≤ l*(packedWidth n β)^2 ∧ t.high ≤ 256*2^n ∧ t.width ≤ packedWidth n β ∧
           space t ≤ 256*2^n*packedWidth n β :=
  Walk.run_pass (radix_pass (Nat.le_refl _) (Nat.le_max_right ..))
    hf hg (Nat.le_refl _) (Nat.le_max_left ..)

end MSSC.RAM.Flow.Radix
