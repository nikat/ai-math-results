import MSSC.TierPlan

/-! Reserve the same workspace for every address and key of a split.
Only compact descriptions are required at entry. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join RAM RAM.Flow RAM.Flow.AxisK

variable {n β k q Q a H W : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits) (key : Index n)

def reserve := 3*(s.B.length+1)+n
def next (a : Nat) := a+s.reserve
def labelsAt (a : Nat) := s.next a+s.reserve
def raw (a : Nat) := s.labelsAt a+4*2^n
def limit (a : Nat) := s.raw a+14*2^n+12

theorem limit_eq (a : Nat) : s.limit a = a+6*(s.B.length+1)+2*n+18*2^n+12 := by
  unfold limit raw labelsAt next reserve
  omega

def Source (m : Mem) (a : Nat) :=
  QuotaK.PairInput m a (s.next a) (s.labelsAt a) (s.raw a) (s.left u key) (s.right u key)

theorem room (a : Nat) :
    s.labelsAt a+2*((s.left u key).num+(s.right u key).num) ≤ s.raw a := by
  have left := (s.left_good u key).bound
  have right := (s.right_good u key).bound
  unfold raw; omega

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (QuotaK.command.emit pc)) (init : At H W pc m state)
    (p : AxisK.Prepared β k q f g h s.r m) (hk : k ≤ β) (pos : 0 < Q)
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : s.Source u key m a)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ a) (last : Addr H W (s.limit a)) :
    ∃ t l ds, let result := RAM.run prog state l
      At H W (pc+QuotaK.command.size) t result ∧
      l ≤ (s.left u key).cost+(s.right u key).cost+4 + GatherK.groupCost s.D u Q
        (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
        s.ts s.js (digits n β q) key.val ∧
      OrderK.PairsTape t (s.raw a+12*groupSize s.D u s.ts s.js key.val) ds ∧
      ds.Perm (OrderK.taggedOutput s.D u pos (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
          s.ts s.js (digits n β q) key.val) ∧
      t 34 = ↑(s.raw a+12*groupSize s.D u s.ts s.js key.val+2*groupCount s.D u Q
        (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r) s.ts s.js key.val : Nat) ∧
      AxisK.Prepared β k q f g h s.r t ∧ QuotaK.Frame a (s.limit a) m t ∧
      result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  have cap : s.raw a+OrderK.region key ≤ s.limit a := by
    have := OrderK.region_le key
    unfold limit; omega
  obtain ⟨t,l,ds,done,time,out,perm,dst,prep,frame,elapsed,mem⟩ :=
    QuotaK.linked_group code init p hk pos s.ht s.hj (s.left_good u key) (s.right_good u key)
      (s.left_perm u key) (s.right_perm u key) fits bits src
      (Nat.add_le_add_left (s.left_span u key) _) (Nat.add_le_add_left (s.right_span u key) _)
      (s.room u key a) group modulus lo (last.down cap)
  exact ⟨_,_,_,done,time,out,perm,dst,prep,fun i hi away => frame i hi (by omega),elapsed,mem⟩

end MSSC.Covering.Tier.Plan
