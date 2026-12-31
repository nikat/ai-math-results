import MSSC.PackTrialWords

/-! Sum out the offset index of one true occurrence, preserving
its destination and weight on the selected leg. -/
namespace MSSC.Edition2.Dense.Trial
open Block Parcel Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p} (t : Trial)
    (o : Output) (l : Leg) (z : Target w) (a : w.v.Address) (u : w.v.Part)
    (j : Nat) (k : Fin (4^t.cs.length))

def point :=
  ((t.back w.v.n).query o z k).contribution (volume t.cs)
    (t.first w.v.n) (t.second w.v.n) l j (Target.occurrence a u)

theorem loc :
    ((t.back w.v.n).query o z k).loc l (Target.occurrence a u) =
      label w.v o l z.index a u := by
  cases l <;> cases o <;> simp only [label,Query.loc,z.globalA,z.globalB a,z.globalT] <;> rfl

theorem test :
    (t.first w.v.n (z.A (Target.occurrence a u))).1+
      (t.second w.v.n (z.B (Target.occurrence a u))).1-
      ((t.back w.v.n).query o z k).data.1 =
      (t.event w.v z.index a u).atWidth w.v.n t.g - ↑(offset t.cs k.val) := by
  rw [event,z.globalA,z.globalB a,z.globalT,← t.keys]
  change _+_-(((t.back w.v.n).Z z.T).1+(offset t.cs k.val:Int)) = _
  omega

theorem weight_eq :
    ((t.back w.v.n).query o z k).data.2 *
      ((t.first w.v.n (z.A (Target.occurrence a u))).2 *
        (t.second w.v.n (z.B (Target.occurrence a u))).2) =
      t.weight w.v z.index a u := by
  rw [weight,z.globalA,z.globalB a,z.globalT]
  rfl

theorem point_eq :
    t.point o l z a u j k =
    if ExactFilter.hit (volume t.cs) ((t.event w.v z.index a u).atWidth w.v.n t.g -
        ↑(offset t.cs k.val)) then
      (if w.v.active z.index a ∧ label w.v o l z.index a u = j then
        t.weight w.v z.index a u else 0)
    else 0 := by
  rw [point,Query.contribution,t.loc]
  have h : ((t.back w.v.n).query o z k).z = z := rfl
  simp only [h,Target.amount,t.test,t.weight_eq,← z.globalValid]
  by_cases e : w.v.active z.index a <;> by_cases q : label w.v o l z.index a u = j <;>
    simp [e,q]

theorem offset_total :
    (total (4^t.cs.length) fun i => t.point o l z a u j i) =
      t.term w.v o l z.index a u j := by
  have h := total_congr (fun i => t.point_eq o l z a u j i)
  rw [offsetSum] at h
  rw [h,term]
  by_cases q : t.passed w.v z.index a u <;> unfold passed at q <;> simp [passed,q]

end MSSC.Edition2.Dense.Trial
