import MSSC.ScoreCore

/-! Decode group outputs directly as cell keys. The count is insensitive
to the order of reports, and equal addresses contribute separately. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join Covering.Tier

variable {n V : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)
  (i : Nat) (pos : 0 < V) (X Y Z : Table n) (d : Nat)

def tagKey (F : Fin n → Bool) (z : OrderK.Report) : Nat × Nat :=
  ((z.1-1).toNat, (-z.2).toNat &&& (mask F).val)

def keyVal (l : Label n) : Nat × Nat := (l.1.val,l.2.val)

theorem keyVal_inj {x y : Label n} : keyVal x = keyVal y ↔ x = y := by
  simp only [keyVal,Prod.mk.injEq]
  exact ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2),fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩

theorem masked_val (J : Index n) :
    (mask (fun j => F j && bitsOf J j)).val = J.val &&& (mask F).val := by
  let z : Index n := ⟨J.val &&& (mask F).val,Nat.and_lt_two_pow _ (mask F).isLt⟩
  suffices mask (fun j => F j && bitsOf J j) = z from congrArg Fin.val this
  apply index_ext
  intro j
  simp only [mask_bit,z,Nat.testBit_and,bitsOf,Bool.and_comm]

theorem tagKey_eq (x : Mixed.Cut n) :
    tagKey F (recipientTag (recipient s.r x)) = keyVal (s.cellKey F x) := by
  obtain ⟨target,right⟩ := recipientTag_values (recipient s.r x)
  rw [tagKey,target,right,keyVal,Plan.cellKey]
  exact Prod.ext rfl (masked_val F _).symm

def addressTags (a : Mask.Addr s.D.bits) :=
  (List.range (2^n)).flatMap (OrderK.taggedOutput s.D a pos X Y Z s.ts s.js d)

def allTags := (addresses s.D.bits).flatMap (addressTags s pos X Y Z d)

theorem addressTags_perm (a : Mask.Addr s.D.bits) :
    (addressTags s pos X Y Z d a).Perm
      (((recipients s.r s.cuts).filter (retain s.D a V X Y Z)).map recipientTag) := by
  have groups (ks : List Nat) :
      (ks.flatMap (OrderK.taggedOutput s.D a pos X Y Z s.ts s.js d)).Perm
        (ks.flatMap (groupReports s.D a pos X Y Z s.ts s.js leftTag rightTag)) := by
    induction ks with
    | nil => exact .refl _
    | cons g gs ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (groupRaw_perm s.D a X Y Z s.ts s.js g pos d).append ih
  have raw : (addressTags s pos X Y Z d a).Perm
      (((validLabels s.ts s.js).filter (retain s.D a V X Y Z)).map recipientTag) :=
    (groups _).trans
      (grouped_reports s.D a pos X Y Z s.ht s.hj leftTag rightTag (fun x _ => leftTag_pos x)
        (fun y _ => rightTag_nonpos y) _ List.nodup_range (cover_range s.D a s.ts s.js))
  exact raw.trans ((s.exact_pairs.symm.filter _).map _)

theorem addressTags_count (a : Mask.Addr s.D.bits) (l : Label n) :
    (addressTags s pos X Y Z d a).countP (fun z => decide (tagKey F z = keyVal l)) =
      (recipients s.r (s.cellCuts F l)).countP (retain s.D a V X Y Z) := by
  rw [(addressTags_perm s pos X Y Z d a).countP_eq _,List.countP_map,List.countP_filter,
    recipients,recipients,List.countP_map,List.countP_map,Plan.cellCuts,List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply,tagKey_eq,decide_eq_true_eq,Bool.and_eq_true,keyVal_inj,and_comm]

theorem allTags_count (l : Label n) :
    (allTags s pos X Y Z d).countP (fun z => decide (tagKey F z = keyVal l)) =
      s.D.reports s.r (s.cellCuts F l) (fun x y z => ExactFilter.hit V (X x+Y y-Z z)) := by
  rw [allTags,List.countP_flatMap,reports_eq]
  exact congrArg List.sum (List.map_congr_left fun a _ => addressTags_count s F pos X Y Z d a l)

theorem allTags_length :
    (allTags s pos X Y Z d).length =
      s.D.reports s.r s.cuts (fun x y z => ExactFilter.hit V (X x+Y y-Z z)) := by
  rw [allTags,List.length_flatMap,reports_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [(addressTags_perm s pos X Y Z d a).length_eq,List.length_map,List.countP_eq_length_filter]

theorem allTags_mem {z : OrderK.Report} (hz : z ∈ allTags s pos X Y Z d) :
    ∃ x ∈ s.cuts, z = recipientTag (recipient s.r x) := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hz
  obtain ⟨l,hl,e⟩ := List.mem_map.mp ((addressTags_perm s pos X Y Z d a).mem_iff.mp ha)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
  exact ⟨x,hx,e.symm⟩

variable (β k : Nat) (f g h : Table n)

def stageTags :=
  allTags (s.stagePlan F maps i) pos (AxisK.X β k f g h s.r) (AxisK.Y β k f g h s.r)
    (AxisK.Z β k f g h s.r) d

theorem stageTags_count (l : Label n) :
    (stageTags s F maps i pos d β k f g h).countP (fun z => decide (tagKey F z = keyVal l)) =
      let c := s.cell F opened (s.stageMap F maps) l
      (c.masks i).reports s.r c.cuts (ExactFilter.Readout.query (s.encoder β k f g h) V) :=
  allTags_count (s.stagePlan F maps i) F pos (AxisK.X β k f g h s.r)
    (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r) d l

theorem stageTags_length :
    (stageTags s F maps i pos d β k f g h).length =
      ShiftK.answer (s.stagePlan F maps i) β k V f g h :=
  allTags_length (s.stagePlan F maps i) pos (AxisK.X β k f g h s.r)
    (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r) d

theorem stageTags_mem {z : OrderK.Report} (hz : z ∈ stageTags s F maps i pos d β k f g h) :
    ∃ l ∈ s.cellKeys F, tagKey F z = keyVal l := by
  obtain ⟨x,hx,rfl⟩ := allTags_mem (s.stagePlan F maps i) pos (AxisK.X β k f g h s.r)
    (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r) d hz
  exact ⟨s.cellKey F x,(s.mem_cellKeys F).mpr ⟨x,hx,rfl⟩,tagKey_eq s F x⟩

end MSSC.RAM.Flow.CellSumK
