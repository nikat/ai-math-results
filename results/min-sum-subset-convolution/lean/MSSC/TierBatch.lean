import MSSC.TierPlan
import MSSC.TierReport

/-! Sum the instruction bounds for the quota and join calls over a
whole split. Each structural label is charged once per address and
the output term is nine instructions per actual moving report. -/
namespace MSSC.Covering.Tier.Plan
open Join RAM.Flow

variable {n : Nat} (s : Plan n) (Q : Nat) (X Y Z : Table n) (d : Nat)

def keyIndex (n g : Nat) : Index n := ⟨g % 2^n,Nat.mod_lt _ (Nat.two_pow_pos n)⟩

theorem keyIndex_val (g : Index n) : keyIndex n g.val = g :=
  Fin.ext (Nat.mod_eq_of_lt g.isLt)

def keyCost (u : Mask.Addr s.D.bits) :=
  QuotaK.keyCost s.D u Q X Y Z s.ts s.js d
    (fun g => s.left u (keyIndex n g)) (fun g => s.right u (keyIndex n g))

theorem keyCost_eq (u : Mask.Addr s.D.bits) (g : Index n) :
    s.keyCost Q X Y Z d u g.val = (s.left u g).cost + (s.right u g).cost + 4 +
      GatherK.groupCost s.D u Q X Y Z s.ts s.js d g.val := by
  rw [keyCost,QuotaK.keyCost,keyIndex_val]

def addressCost (u : Mask.Addr s.D.bits) :=
  ((List.range (2^n)).map (s.keyCost Q X Y Z d u)).sum

def batchCost := ((addresses s.D.bits).map (s.addressCost Q X Y Z d)).sum

def records := ((addresses s.D.bits).map fun u => recordCount s.D u s.ts s.js).sum

def recordPrice := 16*n+14*(s.B.length+1)+15+(d*40+60)

def keyPrice := 24*n+42*(s.B.length+1)+24+(d*16+36)

theorem address_cost (u : Mask.Addr s.D.bits) :
    s.addressCost Q X Y Z d u ≤
      s.recordPrice d * recordCount s.D u s.ts s.js + s.keyPrice d * 2^n +
        9*((List.range (2^n)).map (groupCount s.D u Q X Y Z s.ts s.js)).sum := by
  have cover := cover_range s.D u s.ts s.js
  have eq := groupCount_sum s.D u Q X Y Z s.ts s.js List.nodup_range cover
  have h := QuotaK.batch_cost (k:=s.B.length+1) s.D u Q X Y Z s.ts s.js d
    (fun g => s.left u (keyIndex n g)) (fun g => s.right u (keyIndex n g))
    List.nodup_range cover (by
      intro g hg
      have lt := List.mem_range.mp hg
      have px := s.left_perm u (keyIndex n g)
      have py := s.right_perm u (keyIndex n g)
      rw [show (keyIndex n g).val = g from Nat.mod_eq_of_lt lt] at px py
      exact ⟨s.left_good _ _,s.right_good _ _,s.left_length _ _,s.right_length _ _,px,py⟩)
  rw [List.length_range] at h
  rw [eq]
  exact h

private theorem address_sum {α : Type} (us : List α) (cost rows hits : α → Nat) (R K N : Nat)
    (each : ∀ a, cost a ≤ R*rows a + K*N + 9*hits a) :
    (us.map cost).sum ≤ R*(us.map rows).sum + us.length*N*K + 9*(us.map hits).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_add R,Nat.mul_add 9,Nat.succ_mul,Nat.add_mul,Nat.mul_comm N K]
    have := each u
    omega

theorem batch_grouped :
    s.batchCost Q X Y Z d ≤ s.recordPrice d * s.records + 2^s.D.bits * 2^n * s.keyPrice d +
      9*((addresses s.D.bits).map fun u =>
        ((List.range (2^n)).map (groupCount s.D u Q X Y Z s.ts s.js)).sum).sum := by
  have h := address_sum (addresses s.D.bits) (s.addressCost Q X Y Z d)
    (fun u => recordCount s.D u s.ts s.js)
    (fun u => ((List.range (2^n)).map (groupCount s.D u Q X Y Z s.ts s.js)).sum)
    (s.recordPrice d) (s.keyPrice d) (2^n) (s.address_cost Q X Y Z d)
  rw [addresses_length] at h
  exact h

theorem batch_cost :
    s.batchCost Q X Y Z d ≤ s.recordPrice d * s.records + 2^s.D.bits * 2^n * s.keyPrice d +
      9*s.D.reports s.r s.cuts (fun x y z => ExactFilter.hit Q (X x+Y y-Z z)) := by
  rw [cuts,split_reports s.r s.D Q X Y Z s.hp s.len]
  exact s.batch_grouped Q X Y Z d

theorem batch_moving {cells : List (ProbeCell n)} {i : Nat}
    (same : ∀ c ∈ cells, c.masks i = s.D)
    (partition : (cells.flatMap ProbeCell.cuts).Perm s.cuts) :
    s.batchCost Q X Y Z d ≤ s.recordPrice d * s.records + 2^s.D.bits * 2^n * s.keyPrice d +
      9*ExactFilter.count Q (ExactFilter.Readout.moving s.r (event X Y Z) cells i) := by
  rw [count_split s.r s.D Q X Y Z s.hp s.len same partition]
  exact s.batch_grouped Q X Y Z d

end MSSC.Covering.Tier.Plan
