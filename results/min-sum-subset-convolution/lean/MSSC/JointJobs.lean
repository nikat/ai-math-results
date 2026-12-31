import MSSC.JointFilter
import MSSC.CellBits
import MSSC.MovingBound
import MSSC.JobReplay

/-!
Instantiate the joint selector on independently filtered jobs. At each
coordinate, moving events from all cells are allowed, with repetitions.
They can change the chosen digits but never the final answer. A source
gives the three actual arguments of a moving donor. The specification
does not assume access to the result of a convolution.
-/
namespace MSSC.Covering
open Mixed Cells RAM

variable {n : Nat}

structure Moved (n : Nat) where
  L : Index n
  R : Index n
  T : Index n
  apart : L.val + R.val ≠ T.val

def Moved.fromPair (L R T : Index n) {E I : Nat}
    (pair : L.val + R.val + I = T.val + E) (moving : E ≠ I) : Moved n :=
  ⟨L,R,T,by omega⟩

abbrev Source (n : Nat) := List Tint → Groups (Cut n) → Nat → List (Moved n)

def jobWidth (cs : Groups (Cut n)) := max 1 (Greedy.maxCuts cs)

theorem jobWidth_eq {q : List Tint} {a : TaskPlan (orderedType q)}
    {cs : Groups (Cut n)} (hj : cs ∈ jobsFor n q a) :
    jobWidth cs = numCuts a.shape := by
  rw [jobWidth,job_maxCuts hj,Nat.max_eq_right (numCuts_pos a.shape)]

theorem jobWidth_le {p : Policy} {cs : Groups (Cut n)} (hj : cs ∈ jobs n p) :
    jobWidth cs ≤ 2^n :=
  Nat.max_le.mpr ⟨Nat.one_le_pow _ _ (by decide),jobs_maxCuts_bound hj⟩

def InRange (β k : Nat) (h : Table n) : Prop :=
  k ≤ β ∧ ∀ i, 0 ≤ h i ∧ h i < 2^(β+2)

instance (β k : Nat) (h : Table n) : Decidable (InRange β k h) := by
  unfold InRange
  infer_instance

theorem scan_bound (r : Report n) (k : Nat) (s : Index n) :
    0 ≤ scan r k s ∧ scan r k s + 1 < 2^(k+1) := by
  induction k with
  | zero => simp [scan,scanVec]
  | succ k ih =>
    rw [scan_next,Int.pow_succ _ (k+1)]
    have aux (x y : Bool) : 0 ≤ digitChoice x y ∧ digitChoice x y ≤ 2 := by
      cases x <;> cases y <;> decide
    unfold update
    have bd := aux (r k (scan r k) s).1 (r k (scan r k) s).2
    omega

theorem scan_inRange (r : Report n) {β k : Nat} (hk : k ≤ β) :
    InRange β k (scan r k) := by
  refine ⟨hk,fun i => ⟨(scan_bound r k i).1,?_⟩⟩
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1 ≤ β+2)
  have cast (j : Nat) : (2 : Int)^j = ↑((2 : Nat)^j) := by rw [Int.natCast_pow]; rfl
  have bound := (scan_bound r k i).2
  rw [cast] at bound ⊢
  omega

variable (β : Nat) (f g : Table n) (k : Nat) (h : Table n)

theorem genuine_bound (ok : InRange β k h) (c : Cut n) :
    (residual β f g k h c).natAbs < 2^(n+β+7) := by
  have hf := signedPrefix_bound β f k c.2
  have hg := signedPrefix_bound β g k (other c.1 c.2)
  have hs := ok.2 c.1
  have hk := ok.1
  rw [residual,slack,←prefix_other]
  have cast (j : Nat) : (2 : Int)^j = ↑((2 : Nat)^j) := by rw [Int.natCast_pow]; rfl
  rw [cast] at hf hg hs
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ β+1)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : β+2 ≤ n+β+7)
  rw [Nat.pow_succ _ (β+1)] at hs b
  omega

def donorPool (r : Roles) (xs : List (Moved n)) : Joint.Pool :=
  ⟨xs.length,xs.map (fun x => roleEvent β f g k h r x.L x.R x.T 1)⟩

def donorPools (S : Source n) (q : List Tint) (cs : Groups (Cut n)) :=
  (List.range (Joint.bits (jobWidth cs)).length).map fun i =>
    donorPool β f g k h (sortRoles q) (S q cs i)

theorem donorPools_ready (S : Source n) (q : List Tint) (cs : Groups (Cut n))
    (ok : InRange β k h) :
    Joint.Ready (residual β f g k h) (n+β+7) (jobWidth cs)
      (donorPools β f g k h S q cs) cs := by
  refine ⟨by omega,Nat.le_max_left ..,?_,fun x _ => genuine_bound β f g k h ok x,
    by rw [donorPools,List.length_map,List.length_range],?_,?_,?_⟩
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
def jointTrials (S : Source n) : Selector (residual β f g k h) :=
  fun q j =>
    if ok : InRange β k h then
      Joint.trials (shiftedInputForm β f g k h (sortRoles q)) (donorPools_ready β f g k h S q j ok)
    else jobTrials β f g k h q j

theorem jointTrials_complete (S : Source n) (p : Policy) :
    Complete p (jointTrials β f g k h S) := by
  intro q hq j hj
  unfold jointTrials
  split
  · exact (Joint.complete _ _).2
  · exact jobTrials_complete β f g p k h _ hq _ hj

theorem jointTrials_reached (S : Source n) (r : Report n) (hk : k ≤ β)
    (q : List Tint) (j : Groups (Cut n)) :
    jointTrials β f g k (scan r k) S q j =
      Joint.trials (shiftedInputForm β f g k (scan r k) (sortRoles q))
        (donorPools_ready β f g k (scan r k) S q j (scan_inRange r hk)) := by
  rw [jointTrials,dite_eq_left (scan_inRange r hk)]

def jointReplay (p : Policy) (S : Source n) : ReplaySchedule n :=
  fun l y => (selected p (jointTrials β f g l y S)).map directRow

theorem jointReplay_valid (p : Policy) (S : Source n) :
    MomentRows β f g (jointReplay β f g p S) := by
  intro l _ y _
  obtain ⟨sound,keep⟩ := selected_spec (jointTrials_complete β f g l y S p)
  constructor
  · intro row hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    exact sound c hc
  · intro x hx hz
    rw [jointReplay,List.map_map]
    change x ∈ ((selected p (jointTrials β f g l y S)).map id).flatten
    rw [List.map_id]
    exact keep x hx hz

theorem jointReplay_correct (p : Policy) (S : Source n) (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g (jointReplay β f g p S)) = reference f g :=
  (jointReplay_valid β f g p S).correct hf hg

end MSSC.Covering
