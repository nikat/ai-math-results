import MSSC.ChooseAxis
import MSSC.TallyGather

/-! Count a structural group from the prepared axes, preserving the
arrays and using the existing axis digit width for the counter. -/
namespace MSSC.RAM.Flow.AxisK
open Covering Covering.Join

variable {n β k q Q a b c H W : Nat} {f g h : Table n} {m t : Mem}
  {ρ : Roles} {D : MapSpec n} {u : Mask.Addr D.bits}
  {ts js : List (Index n)} {key : Index n} {xs ys : List (Label n)}

theorem tally_eval (p : Prepared β k q f g h ρ m) (hk : k ≤ β) (pos : 0 < Q)
    (ht : ts.Nodup) (hj : js.Nodup)
    (px : xs.Perm (leftGroup D u ts key.val)) (py : ys.Perm (rightGroup D u js key.val))
    (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (src : GatherK.Input m a b c xs ys) (room : GatherK.Layout H W a b c xs.length ys.length)
    (group : m 43 = key.val) (modulus : m 46 = Q)
    (lo : 135*2^n ≤ b) (last : Addr H W (b+OrderK.region key)) :
    ∃ t l, l ≤ GatherK.tallyCost (digits n β q) (groupSize D u ts js key.val) ∧
      Eval H W GatherK.tally m t l ∧
      t 27 = ↑(groupCount D u Q (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) ts js key.val) ∧
      Prepared β k q f g h ρ t ∧ GatherK.Preserves b (OrderK.region key) m t := by
  have pos₂ := Nat.two_pow_pos n
  have tbl : GatherK.Tables m H W (132*2^n) (133*2^n) (134*2^n) key
      (X β k f g h ρ) (Y β k f g h ρ) (Z β k f g h ρ) :=
    ⟨p.head.x,p.head.y,p.head.z,group,by omega,by omega,by omega,
      last.down (by omega),last.down (by omega),last.down (by omega),
      p.vals.left,p.vals.right,p.vals.target⟩
  have hh := minima_bound p.scaled hk
  rw [p.height] at hh
  have width : max (n+(n+β+6)+2+q) (2*(n+1))+4 ≤ W := by
    unfold digits at bits
    omega
  obtain ⟨t,l,time,ev,out,_,save⟩ := GatherK.tally_eval pos ht hj px py
    (shiftedX_bound f g hk hh ρ) (shiftedY_bound f g hk hh ρ) (shiftedZ_bound f g hk hh ρ)
    fits width tbl src room ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
    p.head.bits modulus last
  exact ⟨_,_,time,ev,out,p.keep lo save,save⟩

end MSSC.RAM.Flow.AxisK
