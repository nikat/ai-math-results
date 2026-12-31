import MSSC.TallyRun
import MSSC.TierRun

/-! Run the counter for any key of a split using the common workspace.
The linked result includes the execution time and memory bounds. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join RAM RAM.Flow RAM.Flow.AxisK

variable {n β k q Q a H W : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits) (key : Index n)

theorem tally_eval
    (p : AxisK.Prepared β k q f g h s.r m) (hk : k ≤ β) (pos : 0 < Q)
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : s.Source u key m a)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ a) (last : Addr H W (s.limit a)) :
    ∃ t l, l ≤ (s.left u key).cost+(s.right u key).cost+4 +
        GatherK.tallyCost (digits n β q) (groupSize s.D u s.ts s.js key.val) ∧
      Eval H W QuotaK.tally m t l ∧
      t 27 = ↑(groupCount s.D u Q (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
        s.ts s.js key.val) ∧
      AxisK.Prepared β k q f g h s.r t ∧ QuotaK.Frame a (s.limit a) m t := by
  have cap : s.raw a+OrderK.region key ≤ s.limit a := by
    have := OrderK.region_le key
    unfold limit; omega
  obtain ⟨t,l,time,ev,out,prep,frame⟩ :=
    QuotaK.tally_eval p hk pos s.ht s.hj (s.left_good u key) (s.right_good u key)
      (s.left_perm u key) (s.right_perm u key) fits bits src
      (Nat.add_le_add_left (s.left_span u key) _) (Nat.add_le_add_left (s.right_span u key) _)
      (s.room u key a) group modulus lo (last.down cap)
  exact ⟨_,_,time,ev,out,prep,fun i hi away => frame i hi (by omega)⟩

theorem linked_tally {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (QuotaK.tally.emit pc)) (init : At H W pc m state)
    (p : AxisK.Prepared β k q f g h s.r m) (hk : k ≤ β) (pos : 0 < Q)
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : s.Source u key m a)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ a) (last : Addr H W (s.limit a)) :
    ∃ t l, let result := RAM.run prog state l
      At H W (pc+QuotaK.tally.size) t result ∧
      l ≤ (s.left u key).cost+(s.right u key).cost+4 +
        GatherK.tallyCost (digits n β q) (groupSize s.D u s.ts s.js key.val) ∧
      t 27 = ↑(groupCount s.D u Q (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
        s.ts s.js key.val) ∧
      AxisK.Prepared β k q f g h s.r t ∧ QuotaK.Frame a (s.limit a) m t ∧
      result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  obtain ⟨t,l,time,ev,out,prep,frame⟩ :=
    s.tally_eval u key p hk pos fits bits src group modulus lo last
  obtain ⟨done,elapsed,mem⟩ := ev.cost code init
  exact ⟨_,_,done,time,out,prep,frame,elapsed,mem⟩

end MSSC.Covering.Tier.Plan
