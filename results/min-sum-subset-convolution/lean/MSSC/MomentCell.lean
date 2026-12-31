import MSSC.MomentBounds

/-! Final step for a trial on one open label. The weighted streams
supply registers 11 to 13 and the per-address reports supply 15 and
16. Register 21 is the new open bit and 20 is the actual hit count. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Covering.Bundle Mixed ExactFilter DonorK

variable {n V H W : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Label n) (pos : 0 < V) (d : Nat)
    {zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report} {m : Mem}

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r
local notation "R₀" => residual β f g k h
local notation "τ" => ExactFilter.trial R₀ V
local notation "P₀" => residualPayload X₀ Y₀ Z₀
local notation "kept" => List.filter (Cells.Trial.keep τ) (p.plan.cellCuts p.field l)

structure Registers (V : Nat) (zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report)
    (m : Mem) : Prop where
  zero : m 2 = 0
  count : m 11 = (denseCount p β k f g h i V l : Int)
  left : m 12 = dense (product X₀ (fun _ => 1)) l p β k f g h i V
  right : m 13 = dense (product (fun _ => 1) Y₀) l p β k f g h i V
  target : m 14 = Z₀ l.1
  moved : m 15 = recovered p.field P₀ l (p.stage i).D zs
  copies : m 16 = recovered p.field unitPayload l (p.stage i).D zs
  kernel : m 17 = ((p.stage i).D.kernel l.2 : Int)

theorem label_eval (whole : p.plan.Whole p.field) (openLabel : l ∈ p.keys)
    (ok : InRange β k h) (perm : Reports pos d p β k f g h i zs)
    (bits : width n β (p.stage i).D.bits ≤ W) (regs : Addr H W 79)
    (rd : Registers p β k f g h i l V zs m) :
    ∃ t time, time ≤ 11 ∧ Eval H W check m t time ∧
      t 19 = ((p.stage i).D.kernel l.2 : Int) * ((kept).map R₀).sum ∧
      t 20 = ↑(kept).length ∧ t 21 = (if (updatedPart τ p).opened l then 1 else 0) ∧
      (∀ j, j < 18 ∨ 21 < j → t j = m j) := by
  obtain ⟨hl,op⟩ := List.mem_filter.mp openLabel
  have fit := limits p β k f g h i l pos d whole hl ok perm bits
  have cnt := count_corrected p β k f g h i l pos d hl perm
  obtain ⟨t,time,cost,ev,out,len,flag,frame⟩ := check_eval rd.zero
    (rd.count.trans (unit_eq p β k f g h i V l).symm) rd.left rd.right rd.target rd.moved
    rd.copies rd.kernel ((p.stage i).D.kernel_pos _) cnt fit regs
  refine ⟨t,time,cost,ev,?_,len,?_,frame⟩
  · rw [out,←three,moment_corrected p β k f g h i l pos d hl perm]
  · rw [flag,←three]
    change p.opened l = true at op
    simp only [updatedPart,op,Bool.true_and,good_eq p β k f g h i l pos d hl perm,
      Bool.not_eq_true',decide_eq_false_iff_not]
    split <;> rfl

end MSSC.RAM.Flow.MomentK
