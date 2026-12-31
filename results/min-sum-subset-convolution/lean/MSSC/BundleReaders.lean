import MSSC.BundleReady
import MSSC.BundleBounds

/-! A whole list of splits can share the same deterministic trial loop.
Each stage uses one current moving pool, containing all split occurrences. -/
namespace MSSC.Covering.Bundle
open Tier Mixed ExactFilter RAM.Flow

variable {n J K i V t L : Nat} {r : Roles} (β k : Nat) (f g h : Table n)
    (ps : List (Part n))

open RAM RAM.Flow.ScoreK

variable {H W T d : Nat} {m v : Mem} {R : Nat → Prop} {code reader : Nat → Cmd}

def tailPools (i j : Nat) := (List.range j).map fun a => pool β k f g h ps (i+a)

theorem tail_zero (J : Nat) : tailPools β k f g h ps 0 J = movers β k f g h ps J := by
  simp only [tailPools,movers,Nat.zero_add]

theorem tail_cons (i j : Nat) :
    tailPools β k f g h ps i (j+1) =
      pool β k f g h ps i :: tailPools β k f g h ps (i+1) j := by
  rw [tailPools,List.range_succ_eq_map,List.map_cons,Nat.add_zero,List.map_map,tailPools]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro x _
  rw [Function.comp_apply,show i+x.succ = i+1+x by omega]

def ReportReader (J H W T : Nat) (reader : Nat → Cmd) (R : Nat → Prop) (m : Mem) :=
  ∀ i, i < J → ∀ V, 0 < V → V ≤ 2^trialBits n β J →
    Reader (reader (J-1-i)) false (pool β k f g h ps i) V H W T R m

theorem readers (job : ReportReader β k f g h ps J H W T reader R m)
    (pos : 0 < V) (cap : V ≤ 2^trialBits n β J) :
    Readers reader V H W T R m (movers β k f g h ps J) := by
  rw [←tail_zero]
  suffices aux : ∀ i j, i+j = J →
      Readers reader V H W T R m (tailPools β k f g h ps i j) from aux 0 J (by omega)
  intro i j
  induction j generalizing i with
  | zero => intro _; simp [tailPools,Readers]
  | succ j ih =>
    intro eq
    rw [tail_cons,Readers]
    refine ⟨?_,ih (i+1) (by omega)⟩
    rw [show (tailPools β k f g h ps (i+1) j).length = J-1-i by
      rw [tailPools,List.length_map,List.length_range]; omega]
    exact job i (by omega) V pos cap

def TotalReader (r : Roles) (K J H W T : Nat) (code : Nat → Cmd) (R : Nat → Prop) (m : Mem) :=
  let w := bitWidth J K
  ∀ i, i < J → ∀ V, 0 < V →
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    count V (pool β k f g h ps i) ≤ PayK.reportReserve J K i (pool β k f g h ps i).cap →
    Reader (code (J-1-i)) true (genuine β k f g h ps r K) V H W T R m

theorem accepted (large : K ≤ 2^n) (job : TotalReader β k f g h ps r K J H W T code R m) :
    Accepted code J (n+β+7) (J+1) (2^bitWidth J K) H W T R m
      (genuine β k f g h ps r K) (movers β k f g h ps J) := by
  rw [←tail_zero]
  suffices aux : ∀ i j, i+j = J →
      Accepted code J (n+β+7) (J+1) (2^bitWidth J K) H W T R m
        (genuine β k f g h ps r K) (tailPools β k f g h ps i j) from aux 0 J (by omega)
  intro i j
  induction j generalizing i with
  | zero => intro _; simp [tailPools,Accepted]
  | succ j ih =>
    intro eq
    rw [tail_cons,Accepted]
    refine ⟨?_,ih (i+1) (by omega)⟩
    rw [show (tailPools β k f g h ps (i+1) j).length = j by
      rw [tailPools,List.length_map,List.length_range],show J-j=i+1 by omega]
    intro V pos le cap
    have bound := partial_size large (β:=β) (B:=n+β+7) (by omega) (by omega : i+1 ≤ J)
    rw [show j=J-1-i by omega]
    exact job i (by omega) V pos (Nat.le_trans le bound) (PayK.reportReserve_le cap)

end MSSC.Covering.Bundle
