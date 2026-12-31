import MSSC.TierBatch
import MSSC.TallyGather

/-! Count all matches across the structural keys of a split.
The price depends on the label lists and the digit width alone. -/
namespace MSSC.Covering.Tier.Plan
open Join RAM.Flow

variable {n : Nat} (s : Plan n) (d : Nat)

def tallyKeyCost (u : Mask.Addr s.D.bits) (g : Nat) :=
  (s.left u (keyIndex n g)).cost + (s.right u (keyIndex n g)).cost + 4 +
    GatherK.tallyCost d (groupSize s.D u s.ts s.js g)

theorem tallyKeyCost_eq (u : Mask.Addr s.D.bits) (g : Index n) :
    s.tallyKeyCost d u g.val = (s.left u g).cost + (s.right u g).cost + 4 +
      GatherK.tallyCost d (groupSize s.D u s.ts s.js g.val) := by
  rw [tallyKeyCost,keyIndex_val]

def tallyAddressCost (u : Mask.Addr s.D.bits) :=
  ((List.range (2^n)).map (s.tallyKeyCost d u)).sum

def tallyBatchCost := ((addresses s.D.bits).map (s.tallyAddressCost d)).sum

def tallyRecordPrice := 16*n+14*(s.B.length+1)+15+(d*40+59)

def tallyKeyPrice := 24*n+42*(s.B.length+1)+24+(d*16+37)

theorem tally_key_cost (u : Mask.Addr s.D.bits) (g : Index n) :
    s.tallyKeyCost d u g.val ≤
      s.tallyRecordPrice d * groupSize s.D u s.ts s.js g.val + s.tallyKeyPrice d := by
  have cost := QuotaK.pair_cost (s.left_good u g) (s.right_good u g)
    (s.left_length u g) (s.right_length u g)
  have len : groupSize s.D u s.ts s.js g.val = (s.left u g).num + (s.right u g).num := by
    rw [groupSize,← (s.left_perm u g).length_eq,← (s.right_perm u g).length_eq,
      QuotaK.Desc.length,QuotaK.Desc.length]
  rw [tallyKeyCost_eq,GatherK.tallyCost,tallyRecordPrice,tallyKeyPrice,
    Nat.add_mul (16*n+14*(s.B.length+1)+15) (d*40+59),len]
  omega

private theorem sum_bound {α : Type} (xs : List α) (cost rows : α → Nat) (R K : Nat)
    (each : ∀ a ∈ xs, cost a ≤ R*rows a + K) :
    (xs.map cost).sum ≤ R*(xs.map rows).sum + xs.length*K := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hd := each a List.mem_cons_self
    have tl := ih (fun b hb => each b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
      Nat.mul_add R,Nat.succ_mul]
    omega

theorem tally_address_cost (u : Mask.Addr s.D.bits) :
    s.tallyAddressCost d u ≤
      s.tallyRecordPrice d * recordCount s.D u s.ts s.js + 2^n * s.tallyKeyPrice d := by
  have h := sum_bound (List.range (2^n)) (s.tallyKeyCost d u) (groupSize s.D u s.ts s.js)
    (s.tallyRecordPrice d) (s.tallyKeyPrice d)
    (fun i hi => s.tally_key_cost d u ⟨i,List.mem_range.mp hi⟩)
  rw [List.length_range] at h
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (groupSize_sum_le s.D u s.ts s.js List.nodup_range)) _)

theorem tally_batch_cost :
    s.tallyBatchCost d ≤
      s.tallyRecordPrice d * s.records + 2^s.D.bits * 2^n * s.tallyKeyPrice d := by
  have h := sum_bound (addresses s.D.bits) (s.tallyAddressCost d)
    (fun u => recordCount s.D u s.ts s.js) (s.tallyRecordPrice d) (2^n * s.tallyKeyPrice d)
    (fun u _ => s.tally_address_cost d u)
  rw [addresses_length,← Nat.mul_assoc (2^s.D.bits)] at h
  exact h

end MSSC.Covering.Tier.Plan
