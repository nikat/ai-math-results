import MSSC.MomentCore

/-! Recover a moving payload from the two original tags and the
address of the emitting pass. The pass may permute its reports. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Covering.Bundle Mixed ExactFilter CellSumK

variable {n V : Nat} (s : Tier.Plan n) (F : Fin n → Bool) (pos : 0 < V)
  (X Y Z : Table n) (d : Nat) (P : Payload n) (l : Label n)

def value (D : MapSpec n) (a : Mask.Addr D.bits) (e : OrderK.Report) :=
  let z := decodeTag n e
  P (donor D a z) z.2 z.1

def score (D : MapSpec n) (a : Mask.Addr D.bits) (e : OrderK.Report) :=
  if tagKey F e = keyVal l then value P D a e else 0

theorem address_score (a : Mask.Addr s.D.bits) {zs : List OrderK.Report}
    (perm : zs.Perm (addressTags s pos X Y Z d a)) :
    (zs.map (score F P l s.D a)).sum =
      ((recipients s.r (s.cellCuts F l)).map (move s.D V X Y Z P a)).sum := by
  rw [sum_perm (perm.trans (addressTags_perm s pos X Y Z d a)),List.map_map,
    sum_filter,recipients,List.map_map,recipients,List.map_map,Tier.Plan.cellCuts,sum_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,score,tagKey_eq,keyVal_inj,value,decodeTag_recipientTag,
    decide_eq_true_eq,move]
  split <;> split <;> rfl

def recovered (D : MapSpec n) (zs : Mask.Addr D.bits → List OrderK.Report) :=
  ((addresses D.bits).map fun a => ((zs a).map (score F P l D a)).sum).sum

theorem recovered_eq {zs : Mask.Addr s.D.bits → List OrderK.Report}
    (perm : ∀ a, (zs a).Perm (addressTags s pos X Y Z d a)) :
    recovered F P l s.D zs = deduction s.D s.r V X Y Z P (s.cellCuts F l) := by
  unfold recovered deduction
  exact congrArg List.sum (List.map_congr_left fun a _ =>
    address_score s F pos X Y Z d P l a (perm a))

variable (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
  {zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report}

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r

def dense (V : Nat) :=
  gross (p.stage i).D p.plan.r V X₀ Y₀ Z₀ P (p.plan.cellCuts p.field l)

def Reports (zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report) :=
  ∀ a, (zs a).Perm (addressTags (p.stage i) pos X₀ Y₀ Z₀ d a)

theorem stage_corrected (hl : l ∈ p.plan.cellKeys p.field)
    (perm : Reports pos d p β k f g h i zs) :
    dense P l p β k f g h i V - recovered p.field P l (p.stage i).D zs =
      ((p.stage i).D.kernel l.2 : Int) *
        ((recipients p.plan.r (p.plan.cellCuts p.field l)).map (original V X₀ Y₀ Z₀ P)).sum := by
  rw [recovered_eq (p.stage i) p.field pos X₀ Y₀ Z₀ d P l perm]
  apply corrected
  exact p.plan.probes_admissible p.field p.opened p.maps i _
    ((p.plan.mem_cells p.field p.opened (p.plan.stageMap p.field p.maps)).mpr ⟨l,hl,rfl⟩)
    i (Nat.le_refl _)

end MSSC.RAM.Flow.MomentK
