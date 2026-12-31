import MSSC.BundleTables
import MSSC.BundlePrice

/-! One split in a joint trial uses the global allowance for space.
Its time charge depends on the actual number of reports. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

def adjust := Cmd.seq (.seq PayK.generate CellSumK.prepare) CellSumK.settle

theorem adjust_eval {ls : List (Join.Label n)} (whole : p.plan.Whole p.field)
    (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (le : p.hits β k f g h i V ≤ B)
    (rd : PayK.Ready p.plan p.field p.opened p.maps β k q f g h i V J H W b a x B m ls)
    (loB : 80 ≤ b) (need : ∀ j, fixed R j → Exact.stable (familyRegion p.plan b x J) j) :
    ∃ t l, l ≤ p.trialTime β k f g h i V (AxisK.digits n β q) ∧ Eval H W adjust m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(count V (p.genuine β k f g h)) ∧
      t 55 = (p.genuine β k f g h).cap ∧ (∀ j, held R j → t j = m j) := by
  obtain ⟨u,l,zs,time,gen,input,top,right,cap,same,fr⟩ :=
    PayK.generate_eval p.plan p.field p.opened p.maps whole hk pos fits bits width le rd
  obtain ⟨w,prep,out,keep⟩ := CellSumK.prepare_eval p.plan p.field p.opened p.maps width input
  obtain ⟨t,dur,bound,ev,z,o,ans,save⟩ :=
    CellSumK.corrected p.plan p.field p.opened p.maps whole pos width out
  have lo := input.lo
  have low := rd.beginAt
  have glob (j : Nat) (hj : QuotaK.retained j)
      (off : j < a ∨ x-offset (J-1)-3 ≤ j) : t j = u j :=
    (save j hj (by omega)).trans (keep j hj (by omega))
  refine ⟨_,_,?_,(gen.seq prep).seq ev,z,o,ans,(glob 55 (by decide) (by omega)).trans cap,?_⟩
  · have key : ls.length = p.keys.length := rd.keys.length_eq
    rw [key]
    change l ≤ PayK.reportTime (p.stage i) (AxisK.digits n β q) (p.hits β k f g h i V)+27 at time
    change dur ≤ CellSumK.settleTime n (2*n+(p.maps i).bits) p.keys.length
      (p.hits β k f g h i V) at bound
    unfold Part.trialTime
    omega
  · intro j hj
    rcases hj with (hj|hj)|hj
    · have st := need j hj
      have away := st.1.2.1
      exact (glob j st.1.1.1.1 (by omega)).trans (fr j (.inl st))
    · by_cases eq : j = 54
      · subst j; exact (glob 54 (by decide) (by omega)).trans same
      exact (glob j (by unfold QuotaK.retained; omega) (by omega)).trans
        (fr j (.inr (by omega)))
    · have st : Exact.stable (familyRegion p.plan b x J) j := by
        have big := rd.room
        have before := input.sep
        have ending := input.past
        have mask := input.free
        have high := Nat.two_pow_pos n
        unfold Exact.stable familyRegion ShiftK.stable KeyK.kept QuotaK.retained
        omega
      exact (glob j st.1.1.1.1 (by omega)).trans (fr j (.inl st))

end MSSC.RAM.Flow.BundleK
