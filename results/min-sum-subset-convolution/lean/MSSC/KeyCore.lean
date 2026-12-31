import MSSC.KeyLoop

/-! Count all passing moving pairs of one address on the RAM. -/
namespace MSSC.RAM.Flow.KeyK
open Covering Covering.Tier Covering.Join AxisK

variable {n β k q Q d H W A r : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def command := Cmd.seq start loop

def price (s : Plan n) (p : Nat) (u : Mask.Addr s.D.bits) :=
  2^n * (ShapeK.keyPrice s.B.length n + 10) + s.tallyAddressCost p u + 7

def total (s : Plan n) (u : Mask.Addr s.D.bits) (β k Q : Nat) (f g h : Table n) :=
  subtotal s u β k Q f g h (2^n)

theorem total_eq :
    total s u β k Q f g h = s.cuts.countP (fun x =>
      retain s.D u Q (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
        (recipient s.r x)) :=
  s.hits_sum_cuts u Q _ _ _

theorem total_le : total s u β k Q f g h ≤ 2^n * 2^n := s.hits_sum_le u Q _ _ _

theorem command_eval (rd : KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (lo : 135*2^n ≤ d) (far : Addr H W (within s d)) :
    ∃ t l, l ≤ price s (digits n β q) u ∧ Eval H W command m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(total s u β k Q f g h) ∧ Frame s d m t := by
  obtain ⟨v,ev,z,one,rem,old,fr⟩ := start_eval rd.fixed.ptr rd.prepared.head.y
    rd.prepared.head.x lo (far.down (by rw [within_eq]; omega))
  have frame : Frame s d m v := by
    intro j hj ne _
    unfold kept QuotaK.retained at hj
    exact fr j (by omega) (by omega) (by omega) (by omega) ne
  obtain ⟨t,l,time,run,zero,unit,out,save⟩ := loop_eval s u (A:=0) (carry s u rd lo frame)
    hk pos fits bits z one rem old (.inl (Nat.two_pow_pos n)) (Nat.le_refl _) (by
      rw [Nat.zero_add]; exact total_le s u) lo far
  rw [Nat.zero_add] at out
  refine ⟨_,_,?_,ev.seq run,zero,unit,out,fun i hi ne away =>
    (save i hi ne away).trans (frame i hi ne away)⟩
  unfold price Plan.tallyAddressCost
  unfold work at time
  omega

end MSSC.RAM.Flow.KeyK
