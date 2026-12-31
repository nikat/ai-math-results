import MSSC.MomentStream

/-! Once a record has been converted to its signed value, the address
can be forgotten. Sorting, concatenation and splitting into chunks
preserve the two statistics used in the final comparison. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Covering.Bundle Mixed ExactFilter CellSumK

variable {n V H W : Nat} (F : Fin n → Bool) (P : Payload n)
  (D : MapSpec n) (l : Label n) (ds : Mask.Addr D.bits → List OrderK.Report)
  {xs ys : List OrderK.Entry}

def records := (addresses D.bits).flatMap fun u => (ds u).map (entry F P D u)

def atLabel (xs : List OrderK.Entry) := xs.filter (fun e => decide (e.1 = cellIndex l))

def subtotal (φ : Int → Int) (xs : List OrderK.Entry) :=
  ((atLabel l xs).map fun x => φ x.2).sum

theorem subtotal_append (φ : Int → Int) (xs ys : List OrderK.Entry) :
    subtotal l φ (xs++ys) = subtotal l φ xs + subtotal l φ ys := by
  rw [subtotal,atLabel,List.filter_append,List.map_append,List.sum_append]
  rfl

theorem subtotal_perm (φ : Int → Int) (perm : xs.Perm ys) :
    subtotal l φ xs = subtotal l φ ys := sum_perm (perm.filter _) _

theorem subtotal_count (xs : List OrderK.Entry) :
    subtotal l (fun _ => 1) xs = ↑(atLabel l xs).length := by
  unfold subtotal
  induction atLabel l xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega

theorem key_iff {e : OrderK.Report} (ok : CorrectTag n e) :
    cellIndex (tagLabel F e) = cellIndex l ↔ tagKey F e = keyVal l := by
  rw [cellIndex_eq]
  obtain ⟨T,J,_,rfl⟩ := ok
  let r : Label n := (T,mask fun j => F j && bitsOf J j)
  have eq : tagKey F (recipientTag (T,J)) = keyVal r := by
    obtain ⟨ht,hj⟩ := recipientTag_values (T,J)
    simp only [tagKey,keyVal,ht,hj,r,masked_val]
  rw [tagLabel_eq F eq,eq,keyVal_inj]

theorem subtotal_eq (φ : Int → Int)
    (valid : ∀ u, ∀ e ∈ ds u, CorrectTag n e) (perm : xs.Perm (records F P D ds)) :
    subtotal l φ xs = recovered F (fun x y z => φ (P x y z)) l D ds := by
  rw [subtotal_perm l φ perm,subtotal,atLabel,sum_filter,records,sum_flat,recovered]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply,entry,decide_eq_true_eq,key_iff F l (valid u e he),score,value]


variable (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V) (d : Nat)
  {zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report} {m : Mem}

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r
local notation "R₀" => residual β f g k h
local notation "τ" => ExactFilter.trial R₀ V
local notation "P₀" => residualPayload X₀ Y₀ Z₀
local notation "kept" => List.filter (Cells.Trial.keep τ) (p.plan.cellCuts p.field l)

theorem records_valid (perm : Reports pos d p β k f g h i zs) :
    ∀ u, ∀ e ∈ zs u, CorrectTag n e :=
  fun u _ he => address_valid (p.stage i) pos X₀ Y₀ Z₀ d u ((perm u).mem_iff.mp he)

theorem records_eq (perm : Reports pos d p β k f g h i zs)
    (log : xs.Perm (records p.field P₀ (p.stage i).D zs)) :
    ((atLabel l xs).map Prod.snd).sum = recovered p.field P₀ l (p.stage i).D zs ∧
    ((atLabel l xs).length : Int) = recovered p.field unitPayload l (p.stage i).D zs := by
  have h₁ := subtotal_eq p.field P₀ (p.stage i).D l zs id
    (records_valid p β k f g h i pos d perm) log
  have h₂ := subtotal_eq p.field P₀ (p.stage i).D l zs (fun _ => 1)
    (records_valid p β k f g h i pos d perm) log
  rw [subtotal_count] at h₂
  exact ⟨h₁,h₂⟩

theorem records_fit (ok : InRange β k h) (log : xs.Perm (records p.field P₀ (p.stage i).D zs)) :
    (∀ e ∈ xs, e.1 < 2^(2*n)) ∧ OrderK.Fit (2*n+β+8) xs := by
  have each (e : OrderK.Entry) (he : e ∈ xs) :
      e.1 < 2^(2*n) ∧ e.2.natAbs ≤ 2^(2*n+β+8) := by
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp (log.mem_iff.mp he)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    refine ⟨cellIndex_lt _,?_⟩
    let r := decodeTag n z
    let E := donor (p.stage i).D a r
    have lx := AxisK.shiftedX_bound f g ok.1 ok.2 p.plan.r E
    have ly := AxisK.shiftedY_bound f g ok.1 ok.2 p.plan.r r.2
    have lz := AxisK.shiftedZ_bound f g ok.1 ok.2 p.plan.r r.1
    have le : (X₀ E + Y₀ r.2 - Z₀ r.1).natAbs ≤ 2^(n+β+8) := by
      rw [Nat.pow_succ,Nat.pow_succ]
      exact Nat.le_trans (Int.natAbs_sub_le ..) (Nat.le_trans
        (Nat.add_le_add (Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add lx ly)) lz) (by omega))
    exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨fun e he => (each e he).1,fun e he =>
    ⟨Nat.le_trans (Nat.le_of_lt (each e he).1) (Nat.pow_le_pow_right (by decide) (by omega)),
      (each e he).2⟩⟩

theorem check_records_eval (whole : p.plan.Whole p.field) (openLabel : l ∈ p.keys)
    (ok : InRange β k h) (perm : Reports pos d p β k f g h i zs)
    (log : xs.Perm (records p.field P₀ (p.stage i).D zs))
    (bits : width n β (p.stage i).D.bits ≤ W) (regs : Addr H W 79)
    (zero : m 2 = 0) (unit : m 11 = ↑(DonorK.denseCount p β k f g h i V l))
    (left : m 12 = dense (product X₀ (fun _ => 1)) l p β k f g h i V)
    (right : m 13 = dense (product (fun _ => 1) Y₀) l p β k f g h i V)
    (target : m 14 = Z₀ l.1) (sum : m 15 = ((atLabel l xs).map Prod.snd).sum)
    (count : m 16 = (atLabel l xs).length) (kernel : m 17 = ((p.stage i).D.kernel l.2 : Int)) :
    ∃ t time, time ≤ 11 ∧ Eval H W check m t time ∧
      t 19 = ((p.stage i).D.kernel l.2 : Int) * ((kept).map R₀).sum ∧
      t 20 = ↑(kept).length ∧ t 21 = (if (updatedPart τ p).opened l then 1 else 0) ∧
      (∀ j, j < 18 ∨ 21 < j → t j = m j) := by
  obtain ⟨sx,cx⟩ := records_eq l p β k f g h i pos d perm log
  exact label_eval p β k f g h i l pos d whole openLabel ok perm bits regs
    ⟨zero,unit,left,right,target,sum.trans sx,count.trans cx,kernel⟩

end MSSC.RAM.Flow.MomentK
