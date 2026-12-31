import MSSC.CellSumJoin
import MSSC.CellSumLocate

/-! Charge reports by a single join followed by a linear scan. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


variable {a w : Nat} (pay : Join.Label n → Nat) (keys : List (Join.Label n))
    (zs : List OrderK.Report)

def matched := Cmd.seq OrderK.linear (.seq setupTotal total)

def matchTime (w N C : Nat) := OrderK.workSteps w N C + 9 + (7*C+1)

theorem matched_eval
    (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (bound : ∀ l ∈ keys, pay l ≤ 2^w)
    (large : 2*n ≤ w) (bits : w+4 ≤ W)
    (src : m 28 = a) (size : m 30 = (payRaw F opened pay keys zs).length)
    (digits : m 32 = w) (modulus : m 46 = 1)
    (lo : 80 ≤ a) (last : Addr H W (a+12*(payRaw F opened pay keys zs).length+2*zs.length))
    (read : OrderK.Raw m a (payRaw F opened pay keys zs))
    (fit : Data W ↑(zs.map (costTag F opened pay)).sum) :
    let N := (payRaw F opened pay keys zs).length
    ∃ t l, l ≤ matchTime w N zs.length ∧ Eval H W matched m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(zs.map (costTag F opened pay)).sum ∧
      OrderK.Limits a N zs.length m t := by
  let N := (payRaw F opened pay keys zs).length
  let ds := payReports F opened pay keys zs w
  obtain ⟨u,l,time,run,ptr,tape,_,fr⟩ := payLinear_eval F opened pay keys zs positive nd cover
    bound large bits src size digits modulus lo last read
  have le : ds.length ≤ zs.length := payReports_le F opened pay keys zs positive nd cover w
  have far : Addr H W (a+12*N+2*ds.length) := last.down (by
    change a+12*N+2*ds.length ≤ a+12*N+2*zs.length; omega)
  have src' : u 28 = a := (fr 28 (by unfold OrderK.protectedReg OrderK.kept OrderK.locateSafe; decide)
    (by omega)).trans src
  have len : u 30 = N := (fr 30 (by unfold OrderK.protectedReg OrderK.kept OrderK.locateSafe; decide)
    (by omega)).trans size
  obtain ⟨v,setup,z,one,base,rem,acc,frame⟩ := setupTotal_eval src' len ptr lo far
  have eq : 0+(ds.map (fun e => e.1.toNat)).sum = (zs.map (costTag F opened pay)).sum :=
    (Nat.zero_add _).trans (payReports_sum F opened pay keys zs positive nd cover w)
  have ok : ∀ e ∈ ds, 0 ≤ e.1 := fun e he =>
    Int.le_of_lt (payReports_bound F opened pay keys zs positive nd cover bound e he).1
  have read' : OrderK.PairsTape v (a+12*N) ds := tape.congr
    (fun j hj _ => frame j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t,scan,out,keep⟩ := total_eval (A:=0) z one base rem acc read' (by omega) far ok
    (by rw [eq]; exact fit)
  rw [eq] at out
  refine ⟨_,_,?_,run.seq (setup.seq scan),(keep 2 (by decide)).trans z,
    (keep 3 (by decide)).trans one,out,?_⟩
  · change l+(9+(7*ds.length+1)) ≤ matchTime w N zs.length
    change l ≤ OrderK.workSteps w N zs.length at time
    unfold matchTime
    omega
  · intro j hj outside
    have allowed := hj.1
    unfold OrderK.kept at allowed
    change j < a+3*N ∨ a+12*N+2*zs.length ≤ j at outside
    refine (keep j (by unfold stable; omega)).trans ((frame j (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans (fr j hj ?_))
    change j < a+3*N ∨ a+12*N+2*ds.length ≤ j
    omega

end MSSC.RAM.Flow.CellSumK
