import MSSC.MomentTags

/-! For each open label, equality of the two signed totals is the
first-moment test. Comparing before division removes the kernel from
the retry decision. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Covering.Bundle Mixed ExactFilter

variable {n V : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Label n) (pos : 0 < V) (d : Nat) {zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report}

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r
local notation "R₀" => residual β f g k h
local notation "τ" => ExactFilter.trial R₀ V
local notation "ts" => p.plan.cellCuts p.field l

def residualPayload (X Y Z : Table n) : Payload n := fun E J T => X E + Y J - Z T

def unitPayload : Payload n := fun _ _ _ => 1

local notation "P₀" => residualPayload X₀ Y₀ Z₀

theorem mass_eq :
    ((recipients p.plan.r ts).map (original V X₀ Y₀ Z₀ P₀)).sum =
      (((ts).filter (τ).keep).map R₀).sum := by
  rw [sum_filter,recipients,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have eq := shiftedResidual_legal β f g k h p.plan.r
    (splitCuts_legal ((p.plan.mem_cellCuts p.field).mp hx).1)
  simp only [Function.comp_apply,original,residualPayload,recipient_left,ExactFilter.trial]
  change (if hit V (shiftedResidual β f g k h p.plan.r (roleCut p.plan.r x).2
      (other (roleCut p.plan.r x).1 (roleCut p.plan.r x).2) (roleCut p.plan.r x).1)
    then shiftedResidual β f g k h p.plan.r (roleCut p.plan.r x).2
      (other (roleCut p.plan.r x).1 (roleCut p.plan.r x).2) (roleCut p.plan.r x).1 else 0) = _
  rw [eq]; rfl

theorem count_eq :
    ((recipients p.plan.r ts).map (original V X₀ Y₀ Z₀ unitPayload)).sum =
      ↑((ts).filter (τ).keep).length := by
  have ones (xs : List (Cut n)) : (xs.map fun _ => (1 : Int)).sum = ↑xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [←ones,sum_filter,recipients,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have eq := shiftedResidual_legal β f g k h p.plan.r
    (splitCuts_legal ((p.plan.mem_cellCuts p.field).mp hx).1)
  simp only [Function.comp_apply,original,unitPayload,recipient_left,ExactFilter.trial]
  change (if hit V (shiftedResidual β f g k h p.plan.r (roleCut p.plan.r x).2
    (other (roleCut p.plan.r x).1 (roleCut p.plan.r x).2) (roleCut p.plan.r x).1)
    then (1 : Int) else 0) = _
  rw [eq]; rfl

theorem count_corrected (hl : l ∈ p.plan.cellKeys p.field)
    (perm : Reports pos d p β k f g h i zs) :
    dense unitPayload l p β k f g h i V - recovered p.field unitPayload l (p.stage i).D zs =
      ((p.stage i).D.kernel l.2 : Int) * ↑((ts).filter (τ).keep).length := by
  rw [stage_corrected pos d unitPayload l p β k f g h i hl perm,count_eq]

theorem moment_corrected (hl : l ∈ p.plan.cellKeys p.field)
    (perm : Reports pos d p β k f g h i zs) :
    dense P₀ l p β k f g h i V - recovered p.field P₀ l (p.stage i).D zs =
      ((p.stage i).D.kernel l.2 : Int) * (((ts).filter (τ).keep).map R₀).sum := by
  rw [stage_corrected pos d P₀ l p β k f g h i hl perm,mass_eq]

theorem good_eq (hl : l ∈ p.plan.cellKeys p.field)
    (perm : Reports pos d p β k f g h i zs) :
    Cells.good τ ts =
      decide (dense P₀ l p β k f g h i V = recovered p.field P₀ l (p.stage i).D zs) := by
  unfold Cells.good
  have nz : ((p.stage i).D.kernel l.2 : Int) ≠ 0 := by
    have := (p.stage i).D.kernel_pos l.2
    omega
  apply decide_eq_decide.mpr
  symm
  rw [← Int.sub_eq_zero,moment_corrected p β k f g h i l pos d hl perm,Int.mul_eq_zero]
  exact ⟨fun h => h.resolve_left nz,Or.inr⟩

def retryKeys (ls : List (Label n)) (total corr : Label n → Int) :=
  ls.filter (fun z => !decide (total z = corr z))

theorem keys_eq {ls : List (Label n)} (keys : ls.Perm p.keys)
    {total corr : Label n → Int}
    (tot : ∀ z ∈ ls, total z = dense P₀ z p β k f g h i V)
    (sub : ∀ z ∈ ls, corr z = recovered p.field P₀ z (p.stage i).D zs)
    (perm : Reports pos d p β k f g h i zs) :
    (retryKeys ls total corr).Perm (updatedPart τ p).keys := by
  have eq : (updatedPart τ p).keys =
      p.keys.filter (fun z => !Cells.good τ (p.plan.cellCuts p.field z)) := by
    simp only [Part.keys,PayK.labels,List.filter_filter,updatedPart,Bool.and_comm]
  rw [eq,retryKeys]
  refine List.Perm.trans (List.Perm.of_eq (List.filter_congr ?_)) (keys.filter _)
  intro z hz
  have hl := (List.mem_filter.mp (keys.mem_iff.mp hz)).1
  rw [tot z hz,sub z hz,good_eq p β k f g h i z pos d hl perm]

theorem active_keys :
    p.active = p.keys.map (p.plan.cellCuts p.field) := by
  rw [Part.active,Tier.Plan.active,Tier.Plan.probes,Tier.Plan.cells,
    List.filter_map,List.map_map]
  rfl

theorem retry_pending {ls : List (Label n)} (keys : ls.Perm p.keys)
    {total corr : Label n → Int}
    (tot : ∀ z ∈ ls, total z = dense P₀ z p β k f g h i V)
    (sub : ∀ z ∈ ls, corr z = recovered p.field P₀ z (p.stage i).D zs)
    (perm : Reports pos d p β k f g h i zs) :
    ((retryKeys ls total corr).map (p.plan.cellCuts p.field)).Perm (Cells.pending τ p.active) := by
  rw [Part.pending_active,active_keys]
  exact (keys_eq p β k f g h i pos d keys tot sub perm).map _

end MSSC.RAM.Flow.MomentK
