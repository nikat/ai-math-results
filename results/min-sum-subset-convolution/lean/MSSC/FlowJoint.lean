import MSSC.FlowCurrent
import MSSC.JointTape

/-! Interpret the current RAM records as a prefix table for the joint
filter. The argument applies to any current table satisfying the minimum
invariant, independently of the execution that produced it. -/
namespace MSSC.RAM.Flow.Refine
variable {n β k : Nat} {f g : Table n} {m : Mem}

private theorem residual_eq (h : Table n) (i a : Index n) :
    Mixed.residual β f g k h (i,a) = pref β k f a + pref β k g (other i a) - h i := by
  rw [Mixed.residual,slack,← Covering.prefix_other]
  rfl

theorem Current.positive (curr : Current β k f g m) :
    ∀ x, Mixed.Legal x → 0 ≤ Mixed.residual β f g k (fun i => m (recordAddr n i.val)) x := by
  rintro ⟨i,a⟩ ha
  rw [residual_eq]
  exact Int.sub_nonneg_of_le ((curr.minima i).2 a ha)

theorem Current.inRange (curr : Current β k f g m) (hk : k ≤ β) :
    Covering.InRange β k (fun i : Index n => m (recordAddr n i.val)) := by
  refine ⟨hk,?_⟩
  intro i
  dsimp only
  obtain ⟨a,_,eq⟩ := (curr.minima i).1
  change pref β k f a + pref β k g (other i a) = m (recordAddr n i.val) at eq
  have left := pref_bound β k f a
  have right := pref_bound β k g (other i a)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have cast (j : Nat) : (2 : Int)^j = ↑((2 : Nat)^j) := by rw [Int.natCast_pow]; rfl
  rw [cast] at left right
  rw [cast,Nat.pow_succ,Nat.pow_succ]
  omega

theorem Current.replay_pos (curr : Current β k f g m) (hk : k ≤ β)
    {R : ReplaySchedule n} (ok : MomentRows β f g R) (i : Index n) (b : Int) :
    0 < replayCount (R k (fun j => m (recordAddr n j.val))) i (Mixed.tags β f g k i) b ↔
      Tag β k f g i (m (recordAddr n i.val)) b := by
  let h : Table n := fun j => m (recordAddr n j.val)
  obtain ⟨sound,cover⟩ := ok k hk h curr.positive
  have pos (rows : List (ReplayRow (Mixed.Cut n))) (test : Mixed.Cut n → Bool) :
      0 < ReplayRow.total rows test ↔ ReplayRow.total rows test ≠ 0 := by
    have nonneg := ReplayRow.total_nonneg rows test
    omega
  rw [replayCount,pos,ReplayRow.total_ne_zero]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s,a⟩,hx,eq,tag⟩
    change s = i at eq
    subst s
    obtain ⟨c,hc,ha⟩ := List.mem_flatten.mp hx
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨legal,moment⟩ := sound row hr
    have win := zeroMoment row.genuine (fun x h' => curr.positive x (legal x h')) moment _ ha
    rw [residual_eq,Int.sub_eq_zero] at win
    exact ⟨a,legal _ ha,win,tag⟩
  · rintro ⟨a,ha,win,tag⟩
    refine ⟨(i,a),cover _ ha ?_,rfl,tag⟩
    rw [residual_eq,Int.sub_eq_zero]
    exact win

theorem Current.joint_pos (curr : Current β k f g m) (hk : k ≤ β)
    (p : Covering.Policy) (S : Covering.Source n) (i : Index n) (b : Int) :
    0 < replayCount (Covering.jointReplay β f g p S k (fun j => m (recordAddr n j.val)))
      i (Mixed.tags β f g k i) b ↔ Tag β k f g i (m (recordAddr n i.val)) b :=
  curr.replay_pos hk (Covering.jointReplay_valid β f g p S) i b

end MSSC.RAM.Flow.Refine
