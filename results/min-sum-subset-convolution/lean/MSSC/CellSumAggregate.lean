import MSSC.CellSumKernel
import MSSC.CellSumPlan
import MSSC.CellSumPay

/-! A second correction rule avoids a separate report counter
per cell. Scale by the address count and subtract the total charge
of the emitted tags before doing one final division. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)

def scaled (N : Nat) (x : Row) := N / x.kernel * x.dense
def charge (N : Nat) (x : Row) := N / x.kernel * x.reports

theorem balance (N : Nat) (xs : List Row)
    (good : ∀ x ∈ xs, x.dense = x.kernel*x.value+x.reports ∧ x.kernel ∣ N) :
    (xs.map (scaled N)).sum = N * (xs.map Row.value).sum + (xs.map (charge N)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨eq,dvd⟩ := good x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun y hy => good y (List.mem_cons_of_mem _ hy)),scaled,charge,eq,
      Nat.mul_add,← Nat.mul_assoc,Nat.div_mul_cancel dvd,Nat.mul_add N]
    omega

variable (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V) (d : Nat)

def weight (l : Join.Label n) :=
  2^(maps i).bits / (s.stageMap F maps i).kernel l.2

theorem correction :
    ((rows s F opened maps β k f g h i V).map (charge (2^(maps i).bits))).sum =
      ((stageTags s F maps i pos d β k f g h).map (costTag F opened (weight s F maps i))).sum := by
  rw [stageTags_pay,rows,Tier.Plan.probes,Tier.Plan.cells,List.filter_map,
    List.map_map,List.map_map]
  rfl

theorem aggregate (whole : s.Whole F) :
    ((rows s F opened maps β k f g h i V).map (scaled (2^(maps i).bits))).sum =
      2^(maps i).bits * count V (original s F opened maps β k f g h) +
      ((stageTags s F maps i pos d β k f g h).map (costTag F opened (weight s F maps i))).sum := by
  rw [balance,rows_sum,correction s F opened maps β k f g h i pos d]
  · rfl
  intro x hx
  refine ⟨(rows_valid s F opened maps β k f g h i V whole x hx).2.1,?_⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  have eq := congrFun (s.cells_masks (F:=F) (opened:=opened)
    (maps:=s.stageMap F maps) (List.mem_filter.mp hc).1) i
  change (c.masks i).kernel c.J ∣ _
  rw [eq]
  exact kernel_dvd _ _

end MSSC.RAM.Flow.CellSumK
