import MSSC.CellSumTags

/-! Reporting and counting use the same label enumeration. The reporting
bound charges one additional instruction per left label, saves two per
right label and one per key, and pays nine per emitted pair. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Join Covering.Tier CellSumK

variable {n Q : Nat} (s : Plan n) (pos : 0 < Q) (X Y Z : Table n) (d : Nat)
    (u : Mask.Addr s.D.bits)

theorem taggedOutput_length (g : Nat) :
    (OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d g).length =
      groupCount s.D u Q X Y Z s.ts s.js g := by
  rw [OrderK.taggedOutput,OrderK.reports_length,OrderK.sortedRows,
    OrderK.pairCount_perm (OrderK.arrange_perm _ _),OrderK.pairCount_convert,groupRaw_count]

theorem keyCost_identity (g : Nat) :
    s.keyCost Q X Y Z d u g + 2*(rightGroup s.D u s.js g).length + 1 =
      s.tallyKeyCost d u g + (leftGroup s.D u s.ts g).length +
        9*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d g).length := by
  rw [taggedOutput_length,Plan.keyCost,QuotaK.keyCost,Plan.tallyKeyCost,
    GatherK.groupCost,GatherK.workload,OrderK.workSteps,GatherK.tallyCost,groupSize,
    Nat.add_mul (d*40) 59,Nat.mul_add d,← Nat.mul_assoc d]
  omega

theorem keyCost_left (g : Nat) :
    s.keyCost Q X Y Z d u g ≤ s.tallyKeyCost d u g + (leftGroup s.D u s.ts g).length +
      9*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d g).length := by
  rw [←keyCost_identity]
  omega

theorem keyCost_records (g : Nat) :
    s.keyCost Q X Y Z d u g ≤ s.tallyKeyCost d u g + groupSize s.D u s.ts s.js g +
      9*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d g).length := by
  have := keyCost_left s pos X Y Z d u g
  unfold groupSize
  omega

theorem keyCost_scaled (g : Nat) :
    59 * s.keyCost Q X Y Z d u g ≤ 60 * s.tallyKeyCost d u g +
      531*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d g).length := by
  have lo : 59*(leftGroup s.D u s.ts g).length ≤ s.tallyKeyCost d u g := by
    rw [Plan.tallyKeyCost,GatherK.tallyCost,groupSize,Nat.add_mul (d*40) 59]
    omega
  have := keyCost_left s pos X Y Z d u g
  omega

theorem keyCost_le (g : Nat) :
    s.keyCost Q X Y Z d u g ≤ 2*s.tallyKeyCost d u g +
      9*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d g).length := by
  have := keyCost_scaled s pos X Y Z d u g
  omega

private theorem sum_bounds {α : Type} (xs : List α) (cost tally rows : α → Nat)
    (tags : α → List OrderK.Report)
    (each : ∀ x, cost x ≤ tally x + rows x + 9*(tags x).length)
    (scaled : ∀ x, 59*cost x ≤ 60*tally x + 531*(tags x).length) :
    (xs.map cost).sum ≤ (xs.map tally).sum + (xs.map rows).sum + 9*(xs.flatMap tags).length ∧
    59*(xs.map cost).sum ≤ 60*(xs.map tally).sum + 531*(xs.flatMap tags).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ordinary := each x
    have extra := scaled x
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    constructor <;> omega

theorem addressCost_bounds :
    s.addressCost Q X Y Z d u ≤ s.tallyAddressCost d u + recordCount s.D u s.ts s.js +
        9*(addressTags s pos X Y Z d u).length ∧
    59*s.addressCost Q X Y Z d u ≤ 60*s.tallyAddressCost d u +
        531*(addressTags s pos X Y Z d u).length := by
  obtain ⟨a,b⟩ := sum_bounds (List.range (2^n)) (s.keyCost Q X Y Z d u)
    (s.tallyKeyCost d u) (groupSize s.D u s.ts s.js)
    (OrderK.taggedOutput s.D u pos X Y Z s.ts s.js d)
    (keyCost_records s pos X Y Z d u) (keyCost_scaled s pos X Y Z d u)
  exact ⟨Nat.le_trans a (Nat.add_le_add_right (Nat.add_le_add_left
    (groupSize_sum_le s.D u s.ts s.js List.nodup_range) _) _),b⟩

theorem addressCost_le :
    s.addressCost Q X Y Z d u ≤ 2*s.tallyAddressCost d u +
      9*(addressTags s pos X Y Z d u).length := by
  have := (addressCost_bounds s pos X Y Z d u).2
  omega

theorem batchCost_bounds :
    s.batchCost Q X Y Z d ≤ s.tallyBatchCost d + s.records + 9*(allTags s pos X Y Z d).length ∧
    59*s.batchCost Q X Y Z d ≤ 60*s.tallyBatchCost d + 531*(allTags s pos X Y Z d).length :=
  sum_bounds (addresses s.D.bits) (s.addressCost Q X Y Z d) (s.tallyAddressCost d)
    (fun a => recordCount s.D a s.ts s.js) (addressTags s pos X Y Z d)
    (fun a => (addressCost_bounds s pos X Y Z d a).1)
    (fun a => (addressCost_bounds s pos X Y Z d a).2)

theorem batchCost_le :
    s.batchCost Q X Y Z d ≤ 2*s.tallyBatchCost d + 9*(allTags s pos X Y Z d).length := by
  have := (batchCost_bounds s pos X Y Z d).2
  omega

end MSSC.RAM.Flow.PayK
