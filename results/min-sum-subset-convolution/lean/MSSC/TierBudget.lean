import MSSC.TierPools

/-! Relate the report term of each accepted structural pass to
the actual prefix of the selected multiplier list. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join ExactFilter RAM.Flow

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)

variable (β k : Nat) (f g h : Table n) {J : Nat}

def multipliers (J : Nat) :=
  ExactFilter.selected (shiftedInputForm β f g k h s.r) (n+β+7) (s.capacity F) J
    (s.movers F opened maps β k f g h J) (s.active F opened maps)

def partialMod (J i : Nat) := ((s.multipliers F opened maps β k f g h J).take (i+1)).prod

def pool (i : Nat) :=
  Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i

theorem multipliers_bound (ok : InRange β k h) (whole : s.Whole F) (hj : 0 < J) :
    let rs := s.multipliers F opened maps β k f g h J
    rs.length = J ∧ 0 < rs.prod ∧ rs.prod ≤ (n+β+2)^(24*J+1) * 2^n :=
  ExactFilter.modulus_bound (shiftedInputForm β f g k h s.r) (s.ready F opened maps β k f g h ok whole hj)
    (s.capacity_le F) (by omega)

theorem pass_cap (ok : InRange β k h) (whole : s.Whole F) {i : Nat} (hi : i < J) :
    let u := 2 ^ bitWidth J (s.capacity F)
    let P := s.pool F opened maps β k f g h i
    let Q := s.partialMod F opened maps β k f g h J i
    u^(i+1) * ExactFilter.count Q P ≤ (J+1) * P.cap := by
  have hj : 0 < J := by omega
  have caps := (ExactFilter.round_spec (shiftedInputForm β f g k h s.r)
    (s.ready F opened maps β k f g h ok whole hj)).1
  have cap := caps.report_at (i:=i) (by simpa [movers] using hi)
  simp only [Nat.one_mul,movers,List.getElem_map,List.getElem_range] at cap
  exact cap

theorem accepted_cost (ok : InRange β k h) (whole : s.Whole F) {i : Nat} (hi : i < J) (d : Nat) :
    let u := 2 ^ bitWidth J (s.capacity F)
    let P := s.pool F opened maps β k f g h i
    let Q := s.partialMod F opened maps β k f g h J i
    let t := s.stagePlan F maps i
    t.batchCost Q (AxisK.X β k f g h s.r) (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r) d ≤
      t.recordPrice d * t.records + 2^t.D.bits * 2^n * t.keyPrice d +
        9*((J+1)*P.cap / u^(i+1)) := by
  have cap := s.pass_cap F opened maps β k f g h ok whole hi
  have bound := Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.two_pow_pos _) (n:=i+1)) |>.mpr
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) cap)
  apply Nat.le_trans (s.probes_batch F opened maps i _ _ _ _ d)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 bound) _

theorem retries (ok : InRange β k h) (whole : s.Whole F) (hj : 0 < J) :
    let cs := s.active F opened maps
    let w := shiftedInputForm β f g k h s.r
    let tests := ExactFilter.trials w (s.ready F opened maps β k f g h ok whole hj)
    (Cells.passes tests cs).2 = [] ∧ Cells.finish tests cs = (Cells.passes tests cs).1 :=
  ExactFilter.complete _ _

end MSSC.Covering.Tier.Plan
