import MSSC.CellSumRead

/-! The correction program does not need exact quotients or
intermediate score registers as inputs. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)

open ScoreK

def original (β k : Nat) (f g h : Table n) :=
  Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps)

theorem value_bound (whole : s.Whole F) :
    count V (original s F opened maps β k f g h) ≤ 2^(2*n) := by
  apply Nat.le_trans (count_le V _)
  · exact genuine_cap_whole s F opened maps β k f g h whole
  · simp only [original,Joint.genuine,List.length_map]
    exact Joint.capacity (s.active_size F opened maps whole)

theorem valid (whole : s.Whole F) (width : (maps i).bits+2*n+2 ≤ W) :
    ∀ x ∈ rows s F opened maps β k f g h i V, Good W x := by
  intro x hx
  obtain ⟨pos,eq,dc,kc⟩ := rows_valid s F opened maps β k f g h i V whole x hx
  exact ⟨pos,eq,ShiftK.fit (by omega) dc,ShiftK.fit (by omega) kc⟩

theorem clean (b d J : Nat) :
    ∀ j, Exact.stable (familyRegion s b d J) j → stable j := by
  intro j hj
  have allowed := hj.1.1.1.1
  unfold QuotaK.retained at allowed
  unfold stable
  omega

theorem reader (whole : s.Whole F) (width : (maps i).bits+2*n+2 ≤ W)
    (make : Produces c (rows s F opened maps β k f g h i V)
      (original s F opened maps β k f g h) V H W T (Exact.stable (familyRegion s b d J)) v) :
    Reader (.seq c loop) true (original s F opened maps β k f g h)
      V H W T (Exact.stable (familyRegion s b d J)) v :=
  consume make (valid s F opened maps whole width)
    (ShiftK.fit (by omega) (value_bound s F opened maps whole))
    (rows_sum s F opened maps β k f g h i V) (clean s b d J)

def Stages (β k : Nat) (f g h : Table n) (J H W T : Nat) (make : Nat → Cmd)
    (v : Mem) (b d : Nat) :=
  let K := s.capacity F
  let w := bitWidth J K
  ∀ i, i < J → ∀ V, 0 < V →
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    (2^w)^(i+1)*ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap →
    Produces (make (J-1-i)) (rows s F opened maps β k f g h i V)
      (original s F opened maps β k f g h) V H W T (Exact.stable (familyRegion s b d J)) v

theorem genuine {make : Nat → Cmd} (whole : s.Whole F)
    (width : ∀ i < J, (maps i).bits+2*n+2 ≤ W)
    (build : Stages s F opened maps β k f g h J H W T make v b d) :
    GenuineReader s F opened maps β k f g h J H W T (fun j => .seq (make j) loop) v b d := by
  intro i hi M pos le cap
  exact reader s F opened maps whole (width i hi) (build i hi M pos le cap)

end MSSC.RAM.Flow.CellSumK
