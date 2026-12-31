import MSSC.DonorGross
import MSSC.DonorJoin
import MSSC.DonorRights

/-! Keep the address and the complete right input until the last
projection. Equal donors at distinct addresses count separately. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)

abbrev Source (D : MapSpec n) := Mask.Addr D.bits × Index n

def shifted (D : MapSpec n) (T : Index n) (η : Mask.Addr D.bits) (c : Source D) :=
  D.first (other T c.2) c.2 (Mask.translate η c.1)

def sources :=
  ((addresses (p.stage i).D.bits).flatMap fun a =>
    (rights p.plan p.field l).map (Prod.mk a)).filter fun c =>
      (p.stage i).D.valid (shifted (p.stage i).D l.1 γ c)

def test (c : Source (p.stage i).D) :=
  hit V (AxisK.X β k f g h p.plan.r (shifted (p.stage i).D l.1 γ c) +
    AxisK.Y β k f g h p.plan.r c.2 - AxisK.Z β k f g h p.plan.r l.1)

theorem mem_sources (c : Source (p.stage i).D) :
    c ∈ sources p i l γ ↔ c.1 ∈ addresses (p.stage i).D.bits ∧
      c.2 ∈ rights p.plan p.field l ∧
      (p.stage i).D.valid (shifted (p.stage i).D l.1 γ c) = true := by
  rw [sources,List.mem_filter,List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,ha,mem⟩,v⟩
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp mem
    exact ⟨ha,hR,v⟩
  · rintro ⟨ha,hR,v⟩
    exact ⟨⟨_,ha,List.mem_map.mpr ⟨_,hR,rfl⟩⟩,v⟩

private theorem count_ones {α : Type} (xs : List α) (P : α → Bool) :
    xs.countP P = (xs.map fun x => if P x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

theorem sources_count :
    (sources p i l γ).countP (test p β k f g h i V l γ) = denseCount p β k f g h i V l := by
  rw [denseCount,cell_readCount_translate _ _ _ _ _ _ _ _ _ _ γ,
    sources,List.countP_filter,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro α _
  rw [Function.comp_apply,List.countP_map,rights,List.countP_map,count_ones]
  simp only [test,shifted,Function.comp_apply,Bool.and_comm]
  rfl

end MSSC.RAM.Flow.DonorK
