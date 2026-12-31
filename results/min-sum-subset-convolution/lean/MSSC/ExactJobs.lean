import MSSC.JointTape
import MSSC.ExactRetry

/-! A fixed positive number of exact modular stages per job. Each stage
has its own donor pool. Jobs share the stage count but choose their
moduli independently. -/
namespace MSSC.Covering
open Mixed Cells RAM

variable {n : Nat} (β : Nat) (f g : Table n) (k : Nat) (h : Table n)

def exactPools (J : Nat) (S : Source n) (q : List Tint) (cs : Groups (Cut n)) :=
  (List.range J).map fun i =>
    donorPool β f g k h (sortRoles q) (S q cs i)

theorem exactPools_ready (J : Nat) (hj : 0 < J) (S : Source n) (q : List Tint) (cs : Groups (Cut n))
    (ok : InRange β k h) :
    ExactFilter.Ready (residual β f g k h) (n+β+7) (jobWidth cs) J
      (exactPools β f g k h J S q cs) cs := by
  refine ⟨hj,by omega,Nat.le_max_left ..,?_,fun x _ => genuine_bound β f g k h ok x,
    by rw [exactPools,List.length_map,List.length_range],?_,?_,?_⟩
  · intro c hc
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    exact List.le_max_of_mem
      (List.mem_cons.mpr (.inr (List.mem_map_of_mem (f:=List.length) hc)))
  · intro P hP
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    exact Nat.le_of_eq (List.length_map _)
  · intro P hP e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact (roleEvent_small β f g k h (sortRoles q) x.L x.R x.T ok.1 ok.2 1 (.inl x.apart)).2
  · intro P hP e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact decide_eq_true
      (roleEvent_small β f g k h (sortRoles q) x.L x.R x.T ok.1 ok.2 1 (.inl x.apart)).1

/-- The second branch is a total extension to tables that cannot occur
in a bit scan. The first branch always runs at the reached prefixes. -/
def exactTrials (J : Nat) (hj : 0 < J) (S : Source n) : Selector (residual β f g k h) :=
  fun q j =>
    if ok : InRange β k h then
      ExactFilter.trials (shiftedInputForm β f g k h (sortRoles q))
        (exactPools_ready β f g k h J hj S q j ok)
    else jobTrials β f g k h q j

theorem exactTrials_complete (J : Nat) (hj : 0 < J) (S : Source n) (p : Policy) :
    Complete p (exactTrials β f g k h J hj S) := by
  intro q hq j hmem
  unfold exactTrials
  split
  · exact (ExactFilter.complete _ _).2
  · exact jobTrials_complete β f g p k h _ hq _ hmem

theorem exactTrials_reached (J : Nat) (hj : 0 < J) (S : Source n) (r : Report n) (hk : k ≤ β)
    (q : List Tint) (j : Groups (Cut n)) :
    exactTrials β f g k (scan r k) J hj S q j =
      ExactFilter.trials (shiftedInputForm β f g k (scan r k) (sortRoles q))
        (exactPools_ready β f g k (scan r k) J hj S q j (scan_inRange r hk)) := by
  rw [exactTrials,dite_eq_left (scan_inRange r hk)]

def exactReplay (p : Policy) (J : Nat) (hj : 0 < J) (S : Source n) : ReplaySchedule n :=
  fun l y => (selected p (exactTrials β f g l y J hj S)).map directRow

theorem exactReplay_valid (p : Policy) (J : Nat) (hj : 0 < J) (S : Source n) :
    MomentRows β f g (exactReplay β f g p J hj S) := by
  intro l _ y _
  obtain ⟨sound,keep⟩ := selected_spec (exactTrials_complete β f g l y J hj S p)
  constructor
  · intro row hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact sound c hc
  · intro x hx hz
    rw [exactReplay,List.map_map]
    change x ∈ ((selected p (exactTrials β f g l y J hj S)).map id).flatten
    rw [List.map_id]
    exact keep x hx hz

theorem exactReplay_correct (p : Policy) (J : Nat) (hj : 0 < J) (S : Source n)
    (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g (exactReplay β f g p J hj S)) = reference f g :=
  (exactReplay_valid β f g p J hj S).correct hf hg

end MSSC.Covering
