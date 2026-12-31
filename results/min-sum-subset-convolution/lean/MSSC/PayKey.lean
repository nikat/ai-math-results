import MSSC.PayKeyLoop

/-! Report the matches of a single mask address. Register 55 advances
by two cells per reported pair. The group workspace is reused. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK

variable {n β k q Q d b H W : Nat} {f g h : Table n} {m : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def address := Cmd.seq KeyK.start keyLoop

local notation "tags" p:arg =>
  CellSumK.addressTags s p (X β k f g h s.r) (Y β k f g h s.r)
    (Z β k f g h s.r) (digits n β q) u

theorem address_scaled_eval (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (dst : m 55 = b) (lo : 135*2^n ≤ b) (sep : b+2*(tags pos).length ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l ds, 59*l ≤ 60*KeyK.price s (digits n β q) u + 1180*(tags pos).length ∧
      Eval H W address m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 55 = ↑(b+2*(tags pos).length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (tags pos) ∧ KeyFrame s d b (tags pos).length m t := by
  have pow := Nat.two_pow_pos n
  have low : 135*2^n ≤ d := by omega
  obtain ⟨v,ev,z,one,rem,_,fr⟩ := KeyK.start_eval rd.fixed.ptr rd.prepared.head.y
    rd.prepared.head.x low (far.down (by rw [KeyK.within_eq]; omega))
  have frame : KeyK.Frame s d m v := by
    intro j hj ne _
    unfold KeyK.kept QuotaK.retained at hj
    exact fr j (by omega) (by omega) (by omega) (by omega) ne
  have cursor := (fr 55 (by decide) (by decide) (by decide) (by decide) (by omega)).trans dst
  obtain ⟨t,l,ds,time,run,zero,unit,out,tape,perm,save⟩ :=
    keyLoop_eval s u (KeyK.carry s u rd low frame) hk pos fits bits one rem
      (Nat.le_refl _) cursor lo sep far z
  refine ⟨_,_,_,?_,ev.seq run,zero,unit,out,tape,perm,fun i hi ne nd off away =>
    (save i hi ne nd off away).trans (frame i hi nd away)⟩
  have price : KeyK.price s (digits n β q) u = KeyK.work s (digits n β q) u (2^n)+6 := by
    rw [KeyK.price,KeyK.work,Plan.tallyAddressCost]
  rw [price]
  change 59*l ≤ 60*KeyK.work s (digits n β q) u (2^n) + 1180*(tags pos).length at time
  omega

theorem address_eval (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (dst : m 55 = b) (lo : 135*2^n ≤ b) (sep : b+2*(tags pos).length ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l ds, l ≤ 2*KeyK.price s (digits n β q) u + 20*(tags pos).length ∧
      Eval H W address m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 55 = ↑(b+2*(tags pos).length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (tags pos) ∧
      (∀ j, KeyK.kept j → j ≠ 55 → j ≠ d+2 → j < b ∨ b+2*(tags pos).length ≤ j →
        j < ShapeK.base s d ∨ KeyK.within s d ≤ j → t j = m j) := by
  obtain ⟨t,l,ds,time,out⟩ := address_scaled_eval s u rd hk pos fits bits dst lo sep far
  exact ⟨t,l,ds,by omega,out⟩

end MSSC.RAM.Flow.PayK
