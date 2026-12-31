import MSSC.JoinMatch
import MSSC.ExactReadout

/-! Exchange the cut and address sums in a moving report. Each
address then uses its own pair of structural lists. The exchange
preserves repeated cuts and repeated cells. -/
namespace MSSC.Covering.Join
open Mixed Mask RAM.Flow.OrderK

variable {n : Nat} (r : Roles)

def recipient (x : Cut n) : Label n :=
  let d := roleCut r x
  (d.1,other d.1 d.2)

def recipients (xs : List (Cut n)) := xs.map (recipient r)

theorem recipient_left (x : Cut n) :
    other (recipient r x).1 (recipient r x).2 = (roleCut r x).2 := by
  have eq := roleCut_add r x
  apply Fin.ext
  change (roleCut r x).1.val - (other (roleCut r x).1 (roleCut r x).2).val =
    (roleCut r x).2.val
  omega

variable (m : MapSpec n) (Q : Nat) (X Y Z : Table n)

private theorem address_count (x : Cut n) (a : Addr m.bits) :
    let d := roleCut r x
    (m.atAddress d.2 (other d.1 d.2) d.1 (roleCut_add r x) a).countP
      (fun t => ExactFilter.hit Q (X t.L+Y t.R-Z t.T)) =
        if retain m a Q X Y Z (recipient r x) then 1 else 0 := by
  dsimp only
  rw [retain,donor,recipient_left]
  simp only [recipient,MapSpec.atAddress]
  split
  · rename_i fixed
    simp [fixed]
  · rename_i moved
    split
    · rename_i valid
      simp [moved,valid]
    · rename_i invalid
      simp [invalid]

private theorem enumerate_count (x : Cut n) :
    (m.enumerateCut r x).countP (fun t => ExactFilter.hit Q (X t.L+Y t.R-Z t.T)) =
      ((addresses m.bits).filter (fun a => retain m a Q X Y Z (recipient r x))).length := by
  rw [MapSpec.enumerateCut,MapSpec.enumerate,List.countP_flatMap,
    ←List.countP_eq_length_filter]
  induction addresses m.bits with
  | nil => rfl
  | cons a tail ih =>
    rw [List.map_cons,List.sum_cons,Function.comp_apply,address_count,ih,
      List.countP_cons,Nat.add_comm]

theorem reports_eq (xs : List (Cut n)) :
    m.reports r xs (fun x y z => ExactFilter.hit Q (X x+Y y-Z z)) =
      ((addresses m.bits).map fun a =>
        (recipients r xs).countP (retain m a Q X Y Z)).sum := by
  rw [MapSpec.reports,MapSpec.moveCount,MapSpec.allMoves,←List.countP_eq_length_filter,
    List.countP_flatMap]
  simp only [List.countP_eq_length_filter]
  rw [filter_sum_swap (recipients r xs) (addresses m.bits) (fun a => retain m a Q X Y Z),
    recipients,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact enumerate_count r m Q X Y Z x

abbrev Lists (m : MapSpec n) := Addr m.bits → List (Label n)

/-- The structural lists are independent of the trial modulus. -/
def Prepared (xs : List (Cut n)) (us vs : Lists m) : Prop :=
  ∀ a ∈ addresses m.bits, ∃ allowedT allowedJ,
    Labels m a allowedT allowedJ (us a) (vs a) (recipients r xs)

theorem prepared_of_labels {xs : List (Cut n)} {us vs : Lists m}
    {allowedT allowedJ : Index n → Prop}
    (h : ∀ a, Labels m a allowedT allowedJ (us a) (vs a) (recipients r xs)) :
    Prepared r m xs us vs :=
  fun a _ => ⟨_,_,h a⟩

def joined (us vs : Lists m) : Nat :=
  ((addresses m.bits).map fun a =>
    hitCount Q (us a) (vs a) (fun x => leftKey m a x.1 x.2)
      (fun y => rightKey m a y.1 y.2)
      (fun x => X x.1) (fun x => Z x.2) (fun y => Y y.1)).sum

theorem reports_hits (xs : List (Cut n)) (us vs : Lists m)
    (h : Prepared r m xs us vs) :
    m.reports r xs (fun x y z => ExactFilter.hit Q (X x+Y y-Z z)) =
      joined m Q X Y Z us vs := by
  rw [reports_eq,joined]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨_,_,labels⟩ := h a ha
  exact (labels.count Q X Y Z).symm

def event : ProbeCell.Encode n :=
  fun x y z => ⟨X x,Y y,Z z,1⟩

variable (cells : List (ProbeCell n)) (i : Nat)
  (us vs : ∀ c : ProbeCell n, Lists (c.masks i))

theorem count_recipients :
    ExactFilter.count Q (ExactFilter.Readout.moving r (event X Y Z) cells i) =
      (cells.map fun c => ((addresses (c.masks i).bits).map fun a =>
        (recipients r c.cuts).countP (retain (c.masks i) a Q X Y Z)).sum).sum := by
  rw [ExactFilter.Readout.count_reports]
  exact congrArg List.sum (List.map_congr_left fun c _ =>
    reports_eq r (c.masks i) Q X Y Z c.cuts)

/-- The current moving pool is a sum of structural joins even on closed
cells. This identity holds for each map index and each trial. -/
theorem count_reports
    (h : ∀ c ∈ cells, Prepared r (c.masks i) c.cuts (us c) (vs c)) :
    ExactFilter.count Q (ExactFilter.Readout.moving r (event X Y Z) cells i) =
      (cells.map fun c => joined (c.masks i) Q X Y Z (us c) (vs c)).sum := by
  rw [ExactFilter.Readout.count_reports]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  exact reports_hits r (c.masks i) Q X Y Z c.cuts (us c) (vs c) (h c hc)

theorem count_role_reports (β : Nat) (f g : Table n) (k : Nat) (prefixTable : Table n)
    (h : ∀ c ∈ cells, Prepared r (c.masks i) c.cuts (us c) (vs c)) :
    ExactFilter.count Q (ExactFilter.Readout.moving r
      (fun x y z => roleEvent β f g k prefixTable r x y z 1) cells i) =
      (cells.map fun c => joined (c.masks i) Q
        (shiftedValue β (roleX β f g k prefixTable r))
        (shiftedValue β (roleY β f g k prefixTable r))
        (shiftedValue β (roleZ β f g k prefixTable r)) (us c) (vs c)).sum :=
  count_reports r Q _ _ _ cells i us vs h

end MSSC.Covering.Join
