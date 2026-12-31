import MSSC.BundlePart

/-! All splits share one allowance for actual reports. Time is additive,
whereas the reserved intervals are reused by successive splits. -/
namespace MSSC.Covering.Bundle
open Tier RAM.Flow RAM.Flow.PayK RAM.Flow.CellSumK

variable {n i t B V : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (ps : List (Part n))

def Part.trialTime (i V d : Nat) :=
  reportTime (p.stage i) d (p.hits β k f g h i V) + 27 +
  prepareCost n (2^(p.maps i).bits) p.keys.length +
  settleTime n (2*n+(p.maps i).bits) p.keys.length (p.hits β k f g h i V)

def trialTime (i V d : Nat) := (ps.map fun x => x.trialTime β k f g h i V d).sum

def scanCosts (i d : Nat) := (ps.map fun x => ShiftK.scanCost (x.stage i) d).sum

def keyCount := (ps.map fun x => x.keys.length).sum

theorem keyCount_eq : keyCount ps = (active ps).length := by
  rw [keyCount,active,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [Part.active,Plan.active,List.length_map,Plan.probes,Plan.cells,List.filter_map,
    List.length_map]
  rfl

theorem Part.trialTime_le (d : Nat) (small : (p.maps i).bits ≤ t) :
    p.trialTime β k f g h i V d ≤ 3*ShiftK.scanCost (p.stage i) d +
      (95*n+40*t+99)*(p.keys.length + p.hits β k f g h i V + 1) + 27 := by
  have eq : p.trialTime β k f g h i V d =
      correctionTime (p.stage i) d p.keys.length (p.hits β k f g h i V) + 27 := by
    unfold Part.trialTime correctionTime
    rw [show (p.stage i).D.bits = (p.maps i).bits from rfl]
    omega
  rw [eq]
  apply Nat.add_le_add_right
  refine Nat.le_trans (correctionTime_le _ _ _ _) (Nat.add_le_add_left ?_ _)
  exact Nat.mul_le_mul_right _ (by rw [show (p.stage i).D.bits = (p.maps i).bits from rfl]; omega)

theorem trialTime_sharp (d : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t) :
    trialTime β k f g h ps i V d ≤ 3*scanCosts ps i d +
      (95*n+40*t+99)*(keyCount ps + (ps.map fun p => p.hits β k f g h i V).sum + ps.length) +
        27*ps.length := by
  unfold trialTime scanCosts keyCount
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have head := x.trialTime_le β k f g h (V:=V) d (small x List.mem_cons_self)
    have tail := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    simp only [Nat.mul_add (95*n+40*t+99),Nat.mul_one] at head tail ⊢
    omega

theorem trialTime_le (d : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t)
    (hits : (ps.map fun p => p.hits β k f g h i V).sum ≤ B) :
    trialTime β k f g h ps i V d ≤
      3*scanCosts ps i d + (95*n+40*t+126)*(keyCount ps+B+ps.length) := by
  have time := trialTime_sharp β k f g h ps (V:=V) d small
  have grow := Nat.mul_le_mul_left (95*n+40*t+99)
    (show keyCount ps+(ps.map fun p => p.hits β k f g h i V).sum+ps.length ≤
      keyCount ps+B+ps.length by omega)
  rw [show 95*n+40*t+126 = 95*n+40*t+99+27 by omega,
    Nat.add_mul (95*n+40*t+99) 27]
  omega

private theorem member_le (measure : Part n → Nat) (mem : p ∈ ps) :
    measure p ≤ (ps.map measure).sum := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | hm
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

theorem part_hits_le (hits : (ps.map fun x => x.hits β k f g h i V).sum ≤ B) (mem : p ∈ ps) :
    p.hits β k f g h i V ≤ B :=
  Nat.le_trans (member_le p ps (fun x => x.hits β k f g h i V) mem) hits

def trialPeak (i a B : Nat) :=
  ((ps.map fun x => reservedLimit n a (2^(x.maps i).bits) x.keys.length B).max?).getD a

theorem reservedLimit_le_peak (i a B : Nat) (mem : p ∈ ps) :
    reservedLimit n a (2^(p.maps i).bits) p.keys.length B ≤ trialPeak ps i a B := by
  have h := List.mem_map_of_mem
    (f:=fun x : Part n => reservedLimit n a (2^(x.maps i).bits) x.keys.length B) mem
  unfold trialPeak
  cases eq : (ps.map fun x => reservedLimit n a (2^(x.maps i).bits) x.keys.length B).max? with
  | none => rw [List.max?_eq_none_iff.mp eq] at h; contradiction
  | some r => exact (List.max?_eq_some_iff.mp eq).2 _ h

theorem trialPeak_le (a B : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t) :
    trialPeak ps i a B ≤ a+2^t+2^n+12*keyCount ps+14*B+8 := by
  unfold trialPeak
  cases eq : (ps.map fun x => reservedLimit n a (2^(x.maps i).bits) x.keys.length B).max? with
  | none =>
    change a ≤ _
    have := Nat.two_pow_pos t
    have := Nat.two_pow_pos n
    omega
  | some r =>
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp eq).1
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (small x hx)
    have keys : x.keys.length ≤ keyCount ps := member_le x ps (fun y => y.keys.length) hx
    change r ≤ _
    rw [← he,reservedLimit,payLimit]
    omega

theorem reservedLimit_le (a B : Nat) (small : ∀ x ∈ ps, (x.maps i).bits ≤ t) (mem : p ∈ ps) :
    reservedLimit n a (2^(p.maps i).bits) p.keys.length B ≤
      a+2^t+2^n+12*keyCount ps+14*B+8 :=
  Nat.le_trans (reservedLimit_le_peak p ps i a B mem) (trialPeak_le ps a B small)

end MSSC.Covering.Bundle
