import MSSC.ChooseDescriptions
import MSSC.ChooseRun
import MSSC.ChooseCost

/-! Linked group execution from two compact quota specifications. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering Covering.Join AxisK

variable {n β k q Q a b c d H W : Nat} {f g h : Table n} {m t : Mem}
  {ρ : Roles} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n} {x y : Desc n}

theorem linked_group {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (QuotaK.command.emit pc)) (init : At H W pc m state)
    (p : AxisK.Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
    (ht : ts.Nodup) (hj : js.Nodup)
    (hx : x.Good true) (hy : y.Good false)
    (px : (x.list true).Perm (leftGroup D u ts key.val))
    (py : (y.list false).Perm (rightGroup D u js key.val))
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : PairInput m a c b d x y)
    (mid : a+x.span ≤ c) (sep : c+y.span ≤ b) (room : b+2*(x.num+y.num) ≤ d)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ a) (last : Addr H W (d+OrderK.region key)) :
    ∃ t l ds, let result := RAM.run prog state l
      At H W (pc+QuotaK.command.size) t result ∧
      l ≤ x.cost+y.cost+4 + GatherK.groupCost D u Q (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
        ts js (digits n β q) key.val ∧
      OrderK.PairsTape t (d+12*groupSize D u ts js key.val) ds ∧
      ds.Perm (OrderK.taggedOutput D u pos (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
          ts js (digits n β q) key.val) ∧
      t 34 = ↑(d+12*groupSize D u ts js key.val+2*groupCount D u Q
        (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) ts js key.val : Nat) ∧
      AxisK.Prepared β k q f g h ρ t ∧ Frame a (d+OrderK.region key) m t ∧
      result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  obtain ⟨t,l,ds,time,ev,out,perm,dst,prep,save⟩ := QuotaK.command_eval p hk pos ht hj
    hx hy px py fits bits src mid sep room group modulus lo last
  obtain ⟨done,elapsed,mem⟩ := ev.cost code init
  exact ⟨_,_,_,done,time,out,perm,dst,prep,save,elapsed,mem⟩

end MSSC.RAM.Flow.QuotaK
