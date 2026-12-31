import MSSC.AxisGroup
import MSSC.ChoosePerm

/-! Reuse prepared axis tables after generating the two label lists
in arbitrary unranking order. The time bound counts the same hits
as in canonical order, and the tapes agree up to permutation. -/
namespace MSSC.RAM.Flow.AxisK
open Covering Covering.Join

variable {n β k q Q a b c H W : Nat} {f g h : Table n} {m t : Mem}
  {ρ : Roles} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n} {xs ys : List (Label n)}

theorem Prepared.transfer (p : Prepared β k q f g h ρ m)
    (same : ∀ i, i < 2 ∨ i = 8 ∨ i = 9 ∨ i = 32 ∨ 40 ≤ i ∧ i ≤ 42 ∨ 64 ≤ i ∧ i < 135*2^n → t i = m i) :
    Prepared β k q f g h ρ t := by
  have pos := Nat.two_pow_pos n
  obtain ⟨s,h'⟩ := scaled_frame p.scaled (t:=t) (fun i hi => same i (by omega))
  exact ⟨s,h'.trans p.height,⟨(same _ (by omega)).trans p.head.x,(same _ (by omega)).trans p.head.y,
    (same _ (by omega)).trans p.head.z,(same _ (by omega)).trans p.head.bits⟩,
    ⟨fun i => (same _ (by omega)).trans (p.vals.left i),
      fun i => (same _ (by omega)).trans (p.vals.right i),
      fun i => (same _ (by omega)).trans (p.vals.target i)⟩⟩

theorem group_perm_eval (p : Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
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
      Prepared β k q f g h ρ t ∧ GatherK.Preserves b (OrderK.region key) m t := by
  have pos₂ := Nat.two_pow_pos n
  have tbl : GatherK.Tables m H W (132*2^n) (133*2^n) (134*2^n) key
      (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) :=
    ⟨p.head.x,p.head.y,p.head.z,group,by omega,by omega,by omega,
      last.down (by omega),last.down (by omega),last.down (by omega),
      p.vals.left,p.vals.right,p.vals.target⟩
  have hh := minima_bound p.scaled hk
  rw [p.height] at hh
  obtain ⟨t,l,ds,time,ev,out,tape,perm,_,save⟩ := GatherK.command_perm_eval pos ht hj px py
    (shiftedX_bound f g hk hh ρ) (shiftedY_bound f g hk hh ρ) (shiftedZ_bound f g hk hh ρ)
    fits bits tbl src room ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
    p.head.bits modulus last
  exact ⟨_,_,_,time,ev,tape,perm,out,p.keep lo save,save⟩

end MSSC.RAM.Flow.AxisK
