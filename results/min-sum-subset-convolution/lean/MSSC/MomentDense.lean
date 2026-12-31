import MSSC.MomentTrial

/-! The dense first moment of a cell is determined by three ordinary
tensor evaluations, with left weights, right weights and unit weights.
Translation acts on full mask addresses before any summation. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Covering.Bundle Mixed ExactFilter DonorK Kron FuseK

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Label n) (γ : Mask.Addr (p.stage i).D.bits)

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r
local notation "P₀" => residualPayload X₀ Y₀ Z₀

def sourceValue (P : Payload n) (c : DonorK.Source (p.stage i).D) : Int :=
  if DonorK.test p β k f g h i V l γ c then P (shifted (p.stage i).D l.1 γ c) c.2 l.1 else 0

theorem source_eq (P : Payload n) :
    ((sources p i l γ).map (sourceValue p β k f g h i V l γ P)).sum =
      dense P l p β k f g h i V := by
  rw [dense,gross,rights_pairs,
    ←sum_perm (CellSumK.translate_perm γ),sources,sum_filter,sum_flat]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [Function.comp_apply,sourceValue,DonorK.test,point,donor,shifted]
  have aux (u v : Bool) (t : Int) : (if u then if v then t else 0 else 0) =
      (if u && v then t else 0) := by cases u <;> simp
  apply aux

theorem unit_eq : dense unitPayload l p β k f g h i V =
    (denseCount p β k f g h i V l : Int) := by
  rw [←source_eq p β k f g h i V l (Mask.zeroAddr _) unitPayload,
    ←sources_count p β k f g h i V l (Mask.zeroAddr _)]
  induction sources p i l (Mask.zeroAddr _) with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,List.countP_cons,ih]
    simp only [sourceValue,unitPayload]
    cases DonorK.test p β k f g h i V l (Mask.zeroAddr _) c <;> simp <;> omega

def product (u v : Table n) : Payload n := fun E J _ => u E * v J

theorem three :
    dense P₀ l p β k f g h i V =
      dense (product X₀ (fun _ => 1)) l p β k f g h i V +
      dense (product (fun _ => 1) Y₀) l p β k f g h i V -
      Z₀ l.1 * dense unitPayload l p β k f g h i V := by
  simp only [←source_eq p β k f g h i V l (Mask.zeroAddr _)]
  induction sources p i l (Mask.zeroAddr _) with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
    cases he : DonorK.test p β k f g h i V l (Mask.zeroAddr _) c <;>
      simp only [sourceValue,he,product,residualPayload,unitPayload,Bool.false_eq_true,
        ite_false,ite_true,Int.mul_one,Int.one_mul,Int.mul_zero] <;> omega

variable {a b c w m d : Nat} {D : MapSpec n}

def rawLeft (Q : Inputs D a b w d m) (X u : Table n) (x : DonorK.Source D) : Raw a m w d :=
  (Q.A x,Q.U x,X x.2,u x.2)

def rawRight (Q : Inputs D a b w d m) (Y v : Table n) (y : Index n) : Raw b m w d :=
  (Q.B y,Q.W y,Y y,v y)

variable (Q : Inputs (p.stage i).D a b w d m) (T : Tensor3 a b c) (z : Word c m) (o : Word (2^w) d)

def weighted (u v : Table n) :=
  rawSum V T (Q.xs.map (rawLeft Q X₀ u)) (Q.ys.map (rawRight Q Y₀ v)) z o (Z₀ l.1)

theorem weighted_eq (u v : Table n) (hl : l ∈ p.plan.cellKeys p.field)
    (ok : Realizes p i l γ Q T z o) :
    weighted p β k f g h i V l Q T z o u v = dense (product u v) l p β k f g h i V := by
  rw [←source_eq p β k f g h i V l γ (product u v)]
  apply rawSum_pairs V T _ _ z o _ (pairs_perm p i l γ Q hl ok.cover)
  intro x hx y hy
  change Q.value T z o x y = _
  split
  · exact ok.yes x hx y hy ((accept_iff p i l γ hl x y).mp ‹_›)
  · rename_i ne
    exact ok.no x hx y hy (fun h => ne ((accept_iff p i l γ hl x y).mpr h))

theorem weighted_unit (hl : l ∈ p.plan.cellKeys p.field) (ok : Realizes p i l γ Q T z o) :
    weighted p β k f g h i V l Q T z o (fun _ => 1) (fun _ => 1) =
      dense unitPayload l p β k f g h i V := by
  rw [unit_eq]
  exact DonorK.query_eq p β k f g h i V l γ Q T z o hl ok

theorem weighted_moment (hl : l ∈ p.plan.cellKeys p.field) (ok : Realizes p i l γ Q T z o) :
    weighted p β k f g h i V l Q T z o X₀ (fun _ => 1) +
    weighted p β k f g h i V l Q T z o (fun _ => 1) Y₀ -
    Z₀ l.1 * weighted p β k f g h i V l Q T z o (fun _ => 1) (fun _ => 1) =
      dense P₀ l p β k f g h i V := by
  rw [three,weighted_eq p β k f g h i V l γ Q T z o _ _ hl ok,
    weighted_eq p β k f g h i V l γ Q T z o (fun _ => 1) Y₀ hl ok,
    weighted_unit p β k f g h i V l γ Q T z o hl ok]

end MSSC.RAM.Flow.MomentK
