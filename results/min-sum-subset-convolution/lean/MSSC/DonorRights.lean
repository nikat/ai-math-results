import MSSC.BundlePart

/-! For one observed cell, the target is fixed. Its right operands
are exactly the valid members of the split's right layer that agree
with the recorded mask at every observed coordinate. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Join Covering.Tier Mixed

variable {n : Nat} (s : Tier.Plan n) (F : Fin n → Bool) (l : Join.Label n)

def rights := (s.cellCuts F l).map fun c => (recipient s.r c).2

theorem rights_target {c : Cut n} (hc : c ∈ s.cellCuts F l) :
    (recipient s.r c).1 = l.1 :=
  show (s.cellKey F c).1 = l.1 from congrArg Prod.fst ((s.mem_cellCuts F).mp hc).2

theorem rights_pairs :
    recipients s.r (s.cellCuts F l) = (rights s F l).map (Prod.mk l.1) := by
  rw [recipients,rights,List.map_map]
  apply List.map_congr_left
  intro c hc
  exact Prod.ext (rights_target s F l hc) rfl

theorem rights_nodup : (rights s F l).Nodup := by
  have nd := recipients_nodup s.r (s.cellCuts_nodup F l)
    (fun _ hc => splitCuts_legal ((s.mem_cellCuts F).mp hc).1)
  rw [rights_pairs] at nd
  exact List.Pairwise.of_map (S:=Ne) (Prod.mk l.1) (fun _ _ ne eq => ne (congrArg _ eq)) nd

theorem mem_rights (hl : l ∈ s.cellKeys F) {R : Index n} :
    R ∈ rights s F l ↔ Valid l.1 R ∧
      (∀ j, F j = true → bitsOf R j = bitsOf l.2 j) ∧ Quota.Layer s.jp R := by
  rw [rights,List.mem_map]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨mem,rfl⟩ := (s.mem_cellCuts F).mp hc
    refine ⟨recipient_valid s.r c,?_,((mem_layer s.r s.hp s.len (splitCuts_legal mem)).mp mem).2⟩
    intro j hj
    change bitsOf (recipient s.r c).2 j =
      (mask (fun i => F i && bitsOf (recipient s.r c).2 i)).val.testBit j.val
    rw [mask_bit,hj,Bool.true_and]
  · rintro ⟨valid,agree,layer⟩
    obtain ⟨target,fixed⟩ := s.fiber_key hl
    obtain ⟨c,legal,eq⟩ := recipient_exists s.r valid
    refine ⟨c,(s.mem_cellCuts F).mpr ⟨?_,?_⟩,congrArg Prod.snd eq⟩
    · apply (mem_layer s.r s.hp s.len legal).mpr
      rw [eq]
      exact ⟨target,layer⟩
    · simp only [Plan.cellKey,eq]
      refine Prod.ext rfl (index_ext fun j => (mask_bit _ j).trans ?_)
      change (F j && bitsOf R j) = bitsOf l.2 j
      cases hj : F j with
      | true => exact (Bool.true_and _).trans (agree j hj)
      | false =>
        have off : bitsOf l.2 j = false := Bool.eq_false_iff.mpr
          (fun on => Bool.false_ne_true (hj.symm.trans (fixed j on).1))
        rw [off,Bool.false_and]

theorem mem_rights_js (hl : l ∈ s.cellKeys F) {R : Index n} :
    R ∈ rights s F l ↔ Valid l.1 R ∧
      (∀ j, F j = true → bitsOf R j = bitsOf l.2 j) ∧ R ∈ s.js := by
  rw [mem_rights s F l hl]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    (mem_allowed (second s.r) s.hp s.len R).symm

end MSSC.RAM.Flow.DonorK
