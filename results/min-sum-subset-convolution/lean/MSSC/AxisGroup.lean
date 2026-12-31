import MSSC.AxisRun
import MSSC.GatherCore

/-! The three arrays can serve many addresses, keys and moduli. A
group computation leaves the scaled input and all three arrays intact. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k H W b r i d : Nat} {f g h : Table n} {m t : Mem}
  {j : Tint} {rev : Bool}
open Covering.Join

variable {ρ : Roles} {q Q a c : Nat} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n}

structure Prepared (β k q : Nat) (f g h : Table n) (ρ : Roles) (m : Mem) : Prop where
  scaled : Scale.Scaled β k f g m
  height : minima n m = h
  head : Header n β q m
  vals : Values β k f g h ρ m

theorem Prepared.keep (p : Prepared β k q f g h ρ m) (space : 135*2^n ≤ b)
    (fr : GatherK.Preserves b r m t) : Prepared β k q f g h ρ t := by
  have pos := Nat.two_pow_pos n
  have same (i : Nat) (hi : i < 2 ∨ i = 8 ∨ i = 9 ∨ i = 32 ∨ 40 ≤ i ∧ i < 135*2^n) :=
    fr i (by unfold GatherK.free GatherK.safe OrderK.protectedReg OrderK.kept OrderK.locateSafe; omega)
      (by omega)
  obtain ⟨s,h'⟩ := scaled_frame p.scaled (t:=t) (fun i hi => same i (by omega))
  exact ⟨s,h'.trans p.height,⟨(same _ (by omega)).trans p.head.x,(same _ (by omega)).trans p.head.y,
    (same _ (by omega)).trans p.head.z,(same _ (by omega)).trans p.head.bits⟩,
    ⟨fun i => (same _ (by omega)).trans (p.vals.left i),
      fun i => (same _ (by omega)).trans (p.vals.right i),
      fun i => (same _ (by omega)).trans (p.vals.target i)⟩⟩

theorem group_eval (p : Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
    (ht : ts.Nodup) (hj : js.Nodup) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : GatherK.Input m a b c (leftGroup D u ts key.val) (rightGroup D u js key.val))
    (room : GatherK.Layout H W a b c (leftGroup D u ts key.val).length
      (rightGroup D u js key.val).length)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ b) (last : Addr H W (b+OrderK.region key)) :
    ∃ t l, l ≤ GatherK.groupCost D u Q (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
        ts js (digits n β q) key.val ∧ Eval H W GatherK.command m t l ∧
      OrderK.PairsTape t (b+12*groupSize D u ts js key.val)
        (OrderK.taggedOutput D u pos (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ)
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
  obtain ⟨t,l,time,ev,out,tape,_,save⟩ := GatherK.command_eval pos ht hj
    (shiftedX_bound f g hk hh ρ) (shiftedY_bound f g hk hh ρ) (shiftedZ_bound f g hk hh ρ)
    fits bits tbl src room ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
    p.head.bits modulus last
  exact ⟨_,_,time,ev,tape,out,p.keep lo save,save⟩

end MSSC.RAM.Flow.AxisK
