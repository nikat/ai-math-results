import MSSC.SpliceSize

/-! The moving reader always fits inside the charged time of the
corresponding sheet. One finite maximum therefore suffices for both
readers, and the same bound controls the stored patch file. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle LetterK MosaicK ArchiveK ScoreK BundleK

variable {n i s r w K N digit J T : Nat} {L : Spec s r}

theorem moving_le_scan (ps : List (Part n)) (β q i : Nat) :
    movingCost ps β q i ≤ 2*scanCosts ps i (AxisK.digits n β q)+9 := by
  unfold movingCost scanCosts
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have step := StageK.table_charge p i (AxisK.digits n β q)
    rw [List.map_cons, List.sum_cons, List.length_cons, List.map_cons, List.sum_cons,
      ShiftK.cost, show (p.stage i).D.bits = (p.maps i).bits from rfl]
    omega

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)
    (ps : List (Part n)) (β cap t₀ : Nat)

theorem moving_le_price (U : Sheet n i K w L) (J : Nat) :
    movingCost ps β (trialBits n β J) i ≤ ChunkK.price U Z ps β J cap t₀ := by
  have h := moving_le_scan ps β (trialBits n β J) i
  simp only [ChunkK.price, ChunkK.budget]
  omega

def cost := ((List.finRange J).map fun i =>
  ChunkK.price (sheets i.val i.isLt) Z ps β J cap t₀).max?.getD 0

theorem price_le_cost (i : Nat) (hi : i < J) :
    ChunkK.price (sheets i hi) Z ps β J cap t₀ ≤ cost Z sheets ps β cap t₀ := by
  let f := fun j : Fin J => ChunkK.price (sheets j.val j.isLt) Z ps β J cap t₀
  have hit := List.mem_map_of_mem (f:=f) (List.mem_finRange (⟨i,hi⟩ : Fin J))
  change f ⟨i,hi⟩ ≤ ((List.finRange J).map f).max?.getD 0
  cases h : ((List.finRange J).map f).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at hit; contradiction
  | some a => exact (List.max?_eq_some_iff.mp h).2 _ hit

theorem moving_le_cost (i : Nat) (hi : i < J) :
    movingCost ps β (trialBits n β J) i ≤ cost Z sheets ps β cap t₀ :=
  Nat.le_trans (moving_le_price Z ps β cap t₀ (sheets i hi) J)
    (price_le_cost Z sheets ps β cap t₀ i hi)

theorem cost_le (h : ∀ i, ∀ hi : i < J, ChunkK.price (sheets i hi) Z ps β J cap t₀ ≤ T) :
    cost Z sheets ps β cap t₀ ≤ T := by
  let f := fun j : Fin J => ChunkK.price (sheets j.val j.isLt) Z ps β J cap t₀
  change ((List.finRange J).map f).max?.getD 0 ≤ T
  cases hm : ((List.finRange J).map f).max? with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp hm).1
    exact h i.val i.isLt

theorem size_le_price (U : Sheet n i K w L) (J : Nat) :
    8*(1+size U Z ps) ≤ ChunkK.price U Z ps β J cap t₀ := by
  simp only [size, ChunkK.price]
  omega

theorem extent_le_of_price
    (h : ∀ i, ∀ hi : i < J, ChunkK.price (sheets i hi) Z ps β J cap t₀ ≤ T) :
    4*extent Z sheets ps ≤ J*T := by
  let f := fun i : Fin J => size (sheets i.val i.isLt) Z ps
  have bound (xs : List (Fin J)) : 8*(xs.length+(xs.map f).sum) ≤ xs.length*T := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have step : 8*(1+f i) ≤ T :=
        Nat.le_trans (size_le_price Z ps β cap t₀ (sheets i.val i.isLt) J) (h i.val i.isLt)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul xs.length T]
      omega
  have total := bound (List.finRange J)
  rw [List.length_finRange] at total
  change 4*(2*(J+((List.finRange J).map f).sum)) ≤ J*T
  omega

theorem extent_le : 4*extent Z sheets ps ≤ J*cost Z sheets ps β cap t₀ :=
  extent_le_of_price Z sheets ps β cap t₀ (price_le_cost Z sheets ps β cap t₀)

end MSSC.RAM.Flow.SpliceK
