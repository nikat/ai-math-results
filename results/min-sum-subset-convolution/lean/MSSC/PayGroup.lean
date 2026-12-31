import MSSC.ChooseRun

/-! Keep the raw buffer base and input length in registers 28 and 30
when returning from a quota group. The sorter already preserves both
registers, so the report interval needs no additional RAM operations. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z : Nat} {m : Mem}
  {X Y Z : Table n} {g : Index n} {xs ys : List (Label n)}
  {D : Covering.MapSpec n} {u : Mask.Addr D.bits} {ts js : List (Index n)}

theorem command_perm_registers_eval (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (px : xs.Perm (leftGroup D u ts g.val)) (py : ys.Perm (rightGroup D u js g.val))
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : n+B+2+k+4 ≤ W)
    (h : Tables m H W x y z g X Y Z)
    (src : Input m a b c xs ys) (room : Layout H W a b c xs.length ys.length)
    (off : Separate x y z (2^n) b (groupSize D u ts js g.val))
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (last : Addr H W (b+OrderK.region g)) :
    ∃ t l ds, l ≤ workload (n+B+2+k) (leftGroup D u ts g.val).length
        (rightGroup D u js g.val).length (groupCount D u Q X Y Z ts js g.val) ∧
      Eval H W command m t l ∧
      t 34 = ↑(b+12*groupSize D u ts js g.val+2*groupCount D u Q X Y Z ts js g.val : Nat) ∧
      OrderK.PairsTape t (b+12*groupSize D u ts js g.val) ds ∧
      ds.Perm (OrderK.taggedOutput D u pos X Y Z ts js (n+B+2+k) g.val) ∧
      OrderK.Raw t b (outputRows g X Y Z xs ys) ∧ Preserves b (OrderK.region g) m t ∧
      t 28 = b ∧ t 30 = ↑(groupSize D u ts js g.val) := by
  have size : xs.length+ys.length = groupSize D u ts js g.val :=
    by rw [px.length_eq,py.length_eq]; rfl
  obtain ⟨s,ev,len,read,keep⟩ := gather_eval h src room (size.symm ▸ off) hx hy hz (by omega)
  rw [size] at len keep
  have mid := room.mid
  have perm := outputRows_perm X Y Z px py
  have num : (outputRows g X Y Z xs ys).length = groupSize D u ts js g.val :=
    perm.length_eq.trans (groupRaw_size D u X Y Z ts js g.val)
  have cnt : OrderK.residualCount Q (outputRows g X Y Z xs ys) =
      groupCount D u Q X Y Z ts js g.val := by
    rw [← groupRaw_count,← OrderK.pairCount_convert pos,← OrderK.pairCount_convert pos]
    exact OrderK.pairCount_perm (perm.map _)
  have cap := OrderK.region_bound D u Q X Y Z ht hj g
  have reports := outputRows_reports pos X Y Z (n+B+2+k) px py
  have small : OrderK.Small (n+B+2) (outputRows g X Y Z xs ys) :=
    fun e he => groupRaw_small D u X Y Z ts js g.val hx hy hz e (perm.mem_iff.mp he)
  have base := (keep 28 (by decide) (by omega)).trans src.base
  obtain ⟨t,l,time,run,out,tape,raw,save⟩ := OrderK.linear_eval pos base
    (by rw [num]; exact len)
    ((keep 32 (by decide) (by omega)).trans digits)
    ((keep 46 (by decide) (by omega)).trans modulus) mid
    (last.down (by rw [num,cnt]; omega)) read small fits bits
    (outputRows_signed pos g X Y Z xs ys)
    (fun e he => groupRaw_fit D u X Y Z ts js g.val pos _ (by omega) e (reports.mem_iff.mp he))
  rw [num,cnt] at time out save
  rw [num] at tape
  refine ⟨_,_,_,?_,ev.seq run,out,tape,reports,raw,?_,
    (save 28 (by unfold OrderK.protectedReg OrderK.kept OrderK.locateSafe; decide)
      (by omega)).trans base,
    (save 30 (by unfold OrderK.protectedReg OrderK.kept OrderK.locateSafe; decide)
      (by omega)).trans len⟩
  · rw [px.length_eq,py.length_eq]
    unfold workload
    unfold groupSize at time
    omega
  · intro j hj away
    exact (save j hj.2 (by omega)).trans (keep j hj.1 (by omega))

end MSSC.RAM.Flow.GatherK

namespace MSSC.RAM.Flow.AxisK
open Covering Covering.Join

variable {n β k q Q a b c H W : Nat} {f g h : Table n} {m t : Mem}
  {ρ : Roles} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n} {xs ys : List (Label n)}

theorem group_perm_registers_eval (p : Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
    (ht : ts.Nodup) (hj : js.Nodup)
    (px : xs.Perm (leftGroup D u ts key.val)) (py : ys.Perm (rightGroup D u js key.val))
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : GatherK.Input m a b c xs ys) (room : GatherK.Layout H W a b c xs.length ys.length)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ b) (last : Addr H W (b+OrderK.region key)) :
    ∃ t l ds, l ≤ GatherK.groupCost D u Q (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
        ts js (digits n β q) key.val ∧ Eval H W GatherK.command m t l ∧
      OrderK.PairsTape t (b+12*groupSize D u ts js key.val) ds ∧
      ds.Perm (OrderK.taggedOutput D u pos (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
          ts js (digits n β q) key.val) ∧
      t 34 = ↑(b+12*groupSize D u ts js key.val+2*groupCount D u Q
        (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) ts js key.val : Nat) ∧
      Prepared β k q f g h ρ t ∧ GatherK.Preserves b (OrderK.region key) m t ∧
      t 28 = b ∧ t 30 = ↑(groupSize D u ts js key.val) := by
  have pos₂ := Nat.two_pow_pos n
  have tbl : GatherK.Tables m H W (132*2^n) (133*2^n) (134*2^n) key
      (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) :=
    ⟨p.head.x,p.head.y,p.head.z,group,by omega,by omega,by omega,
      last.down (by omega),last.down (by omega),last.down (by omega),
      p.vals.left,p.vals.right,p.vals.target⟩
  have hh := minima_bound p.scaled hk
  rw [p.height] at hh
  obtain ⟨t,l,ds,time,ev,out,tape,perm,_,save,base,len⟩ :=
    GatherK.command_perm_registers_eval pos ht hj px py
    (shiftedX_bound f g hk hh ρ) (shiftedY_bound f g hk hh ρ) (shiftedZ_bound f g hk hh ρ)
    fits bits tbl src room ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
    p.head.bits modulus last
  exact ⟨_,_,_,time,ev,tape,perm,out,p.keep lo save,save,base,len⟩

end MSSC.RAM.Flow.AxisK

namespace MSSC.RAM.Flow.QuotaK
open Covering Covering.Join AxisK

variable {n β k q Q a b c d H W : Nat} {f g h : Table n} {m t : Mem}
  {ρ : Roles} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n} {x y : Desc n}

theorem command_registers_eval (p : AxisK.Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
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
      AxisK.Prepared β k q f g h ρ t ∧ Frame a (d+OrderK.region key) m t ∧
      t 28 = d ∧ t 30 = ↑(groupSize D u ts js key.val) := by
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
  obtain ⟨t,r,ds,cost,run,out,perm,dst,prep,save,base,len⟩ :=
    group_perm_registers_eval ready hk pos ht hj px py fits bits tapes layout
    ((keep _ (by decide) (by omega)).trans group)
    ((keep _ (by decide) (by omega)).trans modulus) (by omega) last
  refine ⟨_,_,_,Nat.add_le_add time cost,ev.seq run,out,perm,dst,prep,?_,base,len⟩
  intro i hi away
  have free : GatherK.free i := by
    unfold retained at hi
    unfold GatherK.free GatherK.safe OrderK.protectedReg OrderK.kept OrderK.locateSafe
    omega
  exact (save i free (by omega)).trans (keep i hi (by omega))

end MSSC.RAM.Flow.QuotaK
