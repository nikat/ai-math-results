import MSSC.PackEvidenceChannels

/-! Restoring the original cut shows that each tested residual
lies between zero and twice the largest possible prefix. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering Mixed Dense Dense.Contraction

variable {g : Nat} (t : Tape g) (r : Roles) (e d b : Nat)

def slackAt := residual t.β t.left t.right t.k (AxisK.minima t.n t.m)

theorem slack_at (i a : Index t.n) :
    slackAt t (i,a) = Refine.pref t.β t.k t.left a + Refine.pref t.β t.k t.right (other i a)
      - t.m (recordAddr t.n i.val) := by
  rw [slackAt,residual,slack,← prefix_other]
  rfl

theorem restore (i a : Index t.n) (ok : Valid i a) :
    ∃ c : Cut t.n, Legal c ∧ roleCut r c = (i,a) :=
  ⟨roleCut r.reverse (i,a),roleCut_legal ..,roleCut_reverse r.reverse ok⟩

theorem slack_at_role (c : Cut t.n) (ok : Legal c) :
    let u := roleCut r c
    residualAt t r u.2 (other u.1 u.2) u.1 = slackAt t c :=
  roleResidual_eq _ _ _ _ _ _ ok

theorem width (c : Cut t.n) (ok : Legal c) :
    0 ≤ slackAt t c ∧ (slackAt t c).natAbs < 2^(t.β+1) := by
  have pos : 0 ≤ slackAt t c := EmitK.nonnegative t.ready.toCurrent c ok
  refine ⟨pos,?_⟩
  obtain ⟨i,a⟩ := c
  rw [slack_at] at pos ⊢
  have high : (2:Int)^t.k ≤ ↑(2^t.β:Nat) := by
    have a := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) t.hk)
    rw [Int.natCast_pow] at a
    exact a
  have ht : 0 ≤ t.m (recordAddr t.n i.val) := (AxisK.minima_bound t.ready t.hk i).1
  have x := (Refine.pref_bound t.β t.k t.left a).2
  have y := (Refine.pref_bound t.β t.k t.right (other i a)).2
  rw [Nat.pow_succ]
  omega

theorem admissible : Admissible t.n (t.β+1) (X t r e d) (Y t r e d) (Z t r e d) := by
  intro x y z hx hy hz union
  let a : Index t.n := ⟨x,hx⟩
  let i : Index t.n := ⟨z,hz⟩
  let j : Index t.n := ⟨y,hy⟩
  obtain ⟨legal,eq⟩ := (union_iff a j i).mp union
  obtain ⟨c,ok,h⟩ := restore t r i a legal
  have matchGap := slack_at_role t r c ok
  dsimp only at matchGap
  rw [h] at matchGap
  change residualAt t r a (other i a) i = _ at matchGap
  rw [eq] at matchGap
  have eqn := (gap_eq t r e d a j i).trans matchGap
  rw [eqn,weight_eq t r e d a j i]
  exact ⟨(width t c ok).1,(width t c ok).2,channel_nonneg ..⟩

end MSSC.Edition2.Evidence
