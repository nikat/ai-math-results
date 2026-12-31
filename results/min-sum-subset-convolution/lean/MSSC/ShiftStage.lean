import MSSC.ShiftCore

/-! A complete moving pool is evaluated for every trial modulus,
even when a cell is closed. The opening predicate only affects
the genuine pool. -/
namespace MSSC.Covering.Tier.Plan
open Join ExactFilter RAM RAM.Flow

variable {n β k q Q a b d H W : Nat} {f g h : Table n} {m : Mem}
  (s : Plan n) (F : Fin n → Bool) (opened : Label n → Bool) (maps : Nat → MapSpec n) (i : Nat)

theorem stage_answer (β k Q : Nat) (f g h : Table n) :
    ShiftK.answer (s.stagePlan F maps i) β k Q f g h =
      count Q (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i) := by
  symm
  apply count_partition s.r (s.stageMap F maps i) Q (s.encoder β k f g h) _
    (s.probes_perm F opened maps)
  intro c hc
  exact congrFun (s.cells_masks hc) i

theorem linked_moving {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (ShiftK.command.emit pc)) (start : At H W pc m state)
    (rd : ShiftK.Compact (s.stagePlan F maps i) m a b d)
    (p : AxisK.Prepared β k q f g h s.r m)
    (modulus : m 46 = Q) (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : (maps i).bits+2*n+2 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+(maps i).bits ≤ b) (sep : b+2^(maps i).bits ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l, let result := RAM.run prog state l
      At H W (pc+ShiftK.command.size) t result ∧
      l ≤ ShiftK.cost (s.stagePlan F maps i) (AxisK.digits n β q) ∧
      t 2 = 0 ∧ t 3 = 1 ∧
      t 27 = ↑(count Q (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i)) ∧
      ShiftK.Shared (s.stagePlan F maps i) β k q Q f g h t d ∧
      ShiftK.Keeps (s.stagePlan F maps i) b d m t ∧
      result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  rw [← s.stage_answer F opened maps i]
  exact ShiftK.linked _ code start rd p modulus hk pos fits bits width lo mid sep far

end MSSC.Covering.Tier.Plan
