import MSSC.BundleLoop

/-! Adapt the two accumulators to the calling convention of a trial. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {xs : List Job}

structure Directory (R : Nat → Prop) (v : Mem) (H W d : Nat) (ptrs : List Nat) : Prop where
  safe : SafeRegs R
  base : v 49 = d
  reg : R 49
  low : 100 ≤ d
  static : ∀ j, d ≤ j → j < d+1+ptrs.length → R j
  len : v d = ptrs.length
  read : QuotaK.Tape v (d+1) ptrs
  far : Addr H W (d+1+ptrs.length)

def scanJobs (c : Cmd) := Cmd.seq start (.seq (visitAll c) finish)

theorem scanJobs_eval (table : Directory R v H W d (xs.map Job.ptr))
    (jobs : ∀ e ∈ xs, Runs c V H W R v e)
    (anc : Anchor R v m) (z : m 2 = 0) (one : m 3 = 1) (mod : m 46 = V)
    (fee : Data W (↑(sumCount xs))) (dc : Data W (↑(sumCap xs))) :
    ∃ t l, l ≤ sumTime xs+7*xs.length+9 ∧ Eval H W (scanJobs c) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(sumCount xs) ∧ t 55 = ↑(sumCap xs) ∧
      t 54 = m 54 ∧ Frame R m t := by
  obtain ⟨safe,root,reg,low,sta,len,read,far⟩ := table
  rw [List.length_map] at sta len far
  have base := (anc 49 reg).trans root
  have regs := far.down (j:=79) (by omega)
  obtain ⟨u,ev,old,src,rem,x,y,fr⟩ := start_eval z one base
    ((anc d (sta d (by omega) (by omega))).trans len) regs (far.down (by omega))
    (far.down (by omega)).data
  have same (j : Nat) (hj : live R j) : u j = m j := by
    apply fr
    rcases hj with h | h
    · have := safe j h.1
      omega
    · omega
  have pre : Anchor (fixed R) v u := fun j hj => (same _ (.inl hj)).trans (anc j hj.1)
  have keep (j : Nat) (hj : d+1 ≤ j) (top : j < d+1+xs.length) : fixed R j :=
    ⟨sta j (by omega) top,by omega⟩
  have tape : QuotaK.Tape u (d+1) (xs.map Job.ptr) := by
    apply QuotaK.tape_congr read
    intro j hj top
    rw [List.length_map] at top
    exact pre j (keep j hj top)
  obtain ⟨w,l,time,loop,z',o',total,cap,first,save⟩ := visits_eval (A:=0) (B:=0) safe jobs pre
    ((fr 2 (by decide)).trans z) ((fr 3 (by decide)).trans one) ((fr 46 (by decide)).trans mod)
    src rem x y tape keep regs far (by simpa using fee) (by simpa using dc)
  rw [Nat.zero_add] at total cap
  obtain ⟨t,run,root',num,limit,frame⟩ := finish_eval z' o' (first.trans old)
    total cap regs (far.down (by omega)) fee dc
  have hold (j : Nat) (hj : live R j) : t j = m j := by
    refine (frame j ?_ ?_ ?_).trans ((save j hj).trans (same j hj))
    all_goals
      rcases hj with h | h
      · have := safe j h.1
        have := h.2
        omega
      · omega
  refine ⟨_,_,by omega,ev.seq (loop.seq run),(frame 2 (by decide) (by decide) (by decide)).trans z',
    (frame 3 (by decide) (by decide) (by decide)).trans o',num,limit,
    hold 54 (.inr (by omega)),?_⟩
  intro j hj
  by_cases eq : j = 49
  · subst j; exact root'.trans base.symm
  apply hold
  rcases hj with h | h
  · exact .inl ⟨h,eq⟩
  · exact .inr (by omega)

theorem scan_reader {P : Joint.Pool} (flag : Bool)
    (table : Directory R v H W d (xs.map Job.ptr)) (jobs : ∀ e ∈ xs, Runs c V H W R v e)
    (fits : P.events.length ≤ P.cap) (dc : Data W (P.cap : Int))
    (counted : sumCount xs = count V P) (capacity : sumCap xs = P.cap)
    (budget : sumTime xs+7*xs.length+9 ≤ T) :
    Reader (scanJobs c) flag P V H W T R v := by
  intro m anc z one mod _
  obtain ⟨t,l,le,ev,z',o',num,cap,same,fr⟩ := scanJobs_eval table jobs anc z one mod
    (by rw [counted]; exact data_le dc (count_le V fits)) (by rw [capacity]; exact dc)
  rw [counted] at num
  rw [capacity] at cap
  exact ⟨_,_,Nat.le_trans le budget,ev,z',o',num,cap,same,fr⟩

end MSSC.RAM.Flow.BundleK
