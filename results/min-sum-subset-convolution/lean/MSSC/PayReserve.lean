import MSSC.PayBudget

/-! Reserve a report tape before a modulus is selected. Eight header
words immediately precede the tape. The acceptance test bounds the
actual number of reports for every modulus reaching this reader. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier CellSumK ExactFilter

def reservedTags (n a M L B : Nat) := payTags n a M L B + 8
def reservedLimit (n a M L B : Nat) := payLimit n a M L B + 8

structure ReservedLayout (H W n a M L C B endAt : Nat) : Prop where
  sep : a+M ≤ payWeights a M L
  free : a+3*L ≤ payWeights a M L
  past : payWeights a M L+2^n ≤ payLabels n a M L
  next : payLabels n a M L+2*L ≤ reservedTags n a M L B
  enough : a+3*(L+C) ≤ reservedTags n a M L B
  last : Addr H W (reservedTags n a M L B+2*C)
  far : Addr H W (a+12*(L+C)+2*C)
  top : payLabels n a M L ≤ endAt
  right : a+12*(L+C)+2*C ≤ endAt
  beforeLabels : payLabels n a M L+2*L ≤ reservedTags n a M L B-8
  beforeMasks : a+M ≤ reservedTags n a M L B-8
  stop : reservedTags n a M L B+2*C ≤ endAt
  upto : reservedTags n a M L B+2*B ≤ endAt
  all : Addr H W (reservedTags n a M L B+2*B)
  header : 8 ≤ reservedTags n a M L B

theorem reserveLayout {H W n a M L C B last : Nat} (le : C ≤ B)
    (fit : Addr H W (reservedLimit n a M L B)) (room : reservedLimit n a M L B ≤ last) :
    ReservedLayout H W n a M L C B last := by
  have := Nat.two_pow_pos n
  have peak := payPeak_le n a M L B
  unfold reservedLimit at fit room
  constructor <;> dsimp only [reservedTags, payTags, payLabels, payWeights] at *
    <;> first | omega | exact fit.down (by omega)

/-- The quotient is taken only once, after multiplying by the allowance. -/
def reportReserve (J K i cap : Nat) := (J+1)*cap / (2^bitWidth J K)^(i+1)

theorem reportReserve_le {J K i cap C : Nat}
    (accepted : (2^bitWidth J K)^(i+1)*C ≤ (J+1)*cap) :
    C ≤ reportReserve J K i cap := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.two_pow_pos _))).mpr
  rw [Nat.mul_comm]
  exact accepted

variable {n : Nat} (s : Plan n)

def reserveTime (p L B : Nat) :=
  3*ShiftK.scanCost s p + (95*n+40*s.D.bits+99)*(L+B+1)

theorem correctionTime_reserve (p L : Nat) {C B : Nat} (le : C ≤ B) :
    correctionTime s p L C ≤ reserveTime s p L B :=
  Nat.le_trans (correctionTime_le s p L C)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show L+C+1 ≤ L+B+1 by omega)) _)

variable (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)
    (β k : Nat) (f g h : Table n) {J i V : Nat}

def stageReserve (J i : Nat) :=
  reportReserve J (s.capacity F) i (s.pool F opened maps β k f g h i).cap

theorem stageReserve_le (J i : Nat) :
    stageReserve s F opened maps β k f g h J i ≤
      reportReserve J (s.capacity F) i (2^((maps i).bits+2*n)) :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (ScoreK.moving_cap_le s F opened maps β k f g h i))

theorem accepted_reports
    (accepted : (2^bitWidth J (s.capacity F))^(i+1)*
      ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap) :
    ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      stageReserve s F opened maps β k f g h J i :=
  reportReserve_le accepted

theorem accepted_tags (pos : 0 < V) (p : Nat)
    (accepted : (2^bitWidth J (s.capacity F))^(i+1)*
      ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap) :
    (stageTags s F maps i pos p β k f g h).length ≤ stageReserve s F opened maps β k f g h J i :=
  Nat.le_trans (Nat.le_of_eq (stageTags_length s F maps i pos p β k f g h))
    (accepted_reports s F opened maps β k f g h accepted)

def stageBudget (J i p : Nat) :=
  reserveTime (s.stagePlan F maps i) p ((s.cellKeys F).filter opened).length
    (stageReserve s F opened maps β k f g h J i)

theorem accepted_time (p : Nat)
    (accepted : (2^bitWidth J (s.capacity F))^(i+1)*
      ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap) :
    reportTime (s.stagePlan F maps i) p (ShiftK.answer (s.stagePlan F maps i) β k V f g h) +
      prepareCost n (2^(maps i).bits) ((s.cellKeys F).filter opened).length +
      CellSumK.cost s F opened maps β k f g h i V ≤ stageBudget s F opened maps β k f g h J i p :=
  correctionTime_reserve (s.stagePlan F maps i) p _
    (accepted_reports s F opened maps β k f g h accepted)

theorem selected_reports (ok : InRange β k h) (whole : s.Whole F) (hi : i < J) :
    ShiftK.answer (s.stagePlan F maps i) β k (s.partialMod F opened maps β k f g h J i) f g h ≤
      stageReserve s F opened maps β k f g h J i := by
  rw [s.stage_answer F opened maps i]
  exact reportReserve_le (s.pass_cap F opened maps β k f g h ok whole hi)

/-- Sum the actual correction bounds over the selected passes. -/
theorem selected_time (ok : InRange β k h) (whole : s.Whole F) (J p : Nat) :
    ((List.range J).map fun i => correctionTime (s.stagePlan F maps i) p
      ((s.cellKeys F).filter opened).length
      (ShiftK.answer (s.stagePlan F maps i) β k (s.partialMod F opened maps β k f g h J i) f g h)).sum ≤
    ((List.range J).map fun i => stageBudget s F opened maps β k f g h J i p).sum := by
  have add (xs : List Nat) (A B : Nat → Nat) (le : ∀ i ∈ xs, A i ≤ B i) :
      (xs.map A).sum ≤ (xs.map B).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (le x List.mem_cons_self)
        (ih (fun i hi => le i (List.mem_cons_of_mem _ hi)))
  apply add
  intro j hj
  exact correctionTime_reserve (s.stagePlan F maps j) p _
    (selected_reports s F opened maps β k f g h ok whole (List.mem_range.mp hj))

end MSSC.RAM.Flow.PayK
