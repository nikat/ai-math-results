import MSSC.ChooseAxis
import MSSC.ChoosePair

/-! A group starts with two compact descriptions. Storage for labels
can be recycled as soon as this command returns. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering Covering.Join AxisK

variable {n β k q Q a b c d H W : Nat} {f g h : Table n} {m t : Mem}
  {ρ : Roles} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n} {x y : Desc n}

def command := Cmd.seq pair GatherK.command

def Frame (a e : Nat) (m t : Mem) :=
  ∀ i, retained i → i < a ∨ e ≤ i → t i = m i

theorem command_eval (p : AxisK.Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
    (ht : ts.Nodup) (hj : js.Nodup)
    (hx : x.Good true) (hy : y.Good false)
    (px : (x.list true).Perm (leftGroup D u ts key.val))
    (py : (y.list false).Perm (rightGroup D u js key.val))
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : PairInput m a c b d x y)
    (mid : a+x.span ≤ c) (sep : c+y.span ≤ b) (room : b+2*(x.num+y.num) ≤ d)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ a) (last : Addr H W (d+OrderK.region key)) :
    ∃ t l ds, l ≤ x.cost+y.cost+4 + GatherK.groupCost D u Q (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
        ts js (digits n β q) key.val ∧ Eval H W QuotaK.command m t l ∧
      OrderK.PairsTape t (d+12*groupSize D u ts js key.val) ds ∧
      ds.Perm (OrderK.taggedOutput D u pos (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
          ts js (digits n β q) key.val) ∧
      t 34 = ↑(d+12*groupSize D u ts js key.val+2*groupCount D u Q
        (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) ts js key.val : Nat) ∧
      AxisK.Prepared β k q f g h ρ t ∧ Frame a (d+OrderK.region key) m t := by
  have pos₂ := Nat.two_pow_pos n
  have size : x.num+y.num = groupSize D u ts js key.val := by
    rw [← x.length true,← y.length false,px.length_eq,py.length_eq]; rfl
  have cap := OrderK.region_bound D u Q (X β k f g h ρ) (Y β k f g h ρ)
    (Z β k f g h ρ) ht hj key
  obtain ⟨s,l,time,ev,tapes,keep⟩ := pair_eval hx hy src
    (by unfold digits at bits; omega) (by omega) mid sep room (last.down (by omega))
  have ready : AxisK.Prepared β k q f g h ρ s :=
    p.transfer (fun i hi => keep _ (by unfold retained; omega) (by omega))
  have layout : GatherK.Layout H W b d (b+2*x.num) (x.list true).length (y.list false).length := by
    rw [Desc.length,Desc.length]
    exact ⟨by omega,by omega,by omega,last.down (by omega),last.down (by omega),
      last.down (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  obtain ⟨t,r,ds,cost,run,out,perm,dst,prep,save⟩ := group_perm_eval ready hk pos ht hj
    px py fits bits tapes layout ((keep _ (by decide) (by omega)).trans group)
    ((keep _ (by decide) (by omega)).trans modulus) (by omega) last
  refine ⟨_,_,_,Nat.add_le_add time cost,ev.seq run,out,perm,dst,prep,?_⟩
  intro i hi away
  have free : GatherK.free i := by
    unfold retained at hi
    unfold GatherK.free GatherK.safe OrderK.protectedReg OrderK.kept OrderK.locateSafe
    omega
  exact (save i free (by omega)).trans (keep i hi (by omega))

end MSSC.RAM.Flow.QuotaK
