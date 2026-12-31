import MSSC.LetterFrame

/-! Read global quota tests as local letter counts. On a target,
the back of each letter has quota equal to its entire length. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle GridK DonorK MosaicK Kron

variable {n m s d w : Nat} (p : Part n) (slot : Fin m → Fin s → Fin n)
    (loc : Fin d → Fin w → Option (Fin n))

def front (j : Fin m) :=
  ((List.finRange s).filter fun k => p.field (slot j k)).map (slot j)

def back (j : Fin m) :=
  ((List.finRange s).filter fun k => !p.field (slot j k)).map (slot j)

def band (q : Nat) :=
  (List.finRange m).map fun j => (⟨front p slot j,q⟩ : Quota.Part n)

def rest (tail : Nat) :=
  (List.finRange m).map fun j => (⟨back p slot j,tail⟩ : Quota.Part n)

theorem front_count (j : Fin m) (E : Index n) :
    (front p slot j).countP (bitsOf E) = localCount p slot j E := by
  rw [front,List.countP_map,List.countP_filter]
  exact List.countP_congr fun _ _ => iff_of_eq (congrArg (· = true) (Bool.and_comm ..))

theorem back_count (j : Fin m) (E : Index n) :
    (back p slot j).countP (bitsOf E) = tailCount p slot j E := by
  rw [back,List.countP_map,List.countP_filter]
  exact List.countP_congr fun _ _ => iff_of_eq (congrArg (· = true) (Bool.and_comm ..))

theorem back_length (j : Fin m) : (back p slot j).length = capacity p slot j := by
  rw [back,List.length_map,capacity,List.countP_eq_length_filter]

theorem donor (i need : Nat) (outer : Quota.Part n)
    (h : p.plan.checks = outer :: band p slot need) (E : Index n) :
    (p.stage i).D.valid E = true ↔
      outer.positions.countP (bitsOf E) = outer.quota ∧ ∀ j, localCount p slot j E = need := by
  rw [(p.stage i).valid]
  change Quota.Layer p.plan.checks E ↔ _
  rw [h]
  simp only [Quota.Layer,band,List.forall_mem_cons,List.forall_mem_map,
    List.mem_finRange,forall_const,front_count]

theorem seconds (B q tail : Nat) (outer : Quota.Part n)
    (h : p.plan.jp = outer :: ⟨coords loc,B⟩ :: (band p slot q ++ rest p slot tail))
    (E : Index n) :
    E ∈ p.plan.js ↔ outer.positions.countP (bitsOf E) = outer.quota ∧
      suffixWeight (pack loc E) = B ∧ (∀ j, localCount p slot j E = q) ∧
        ∀ j, tailCount p slot j E = tail := by
  have layer : E ∈ p.plan.js ↔ Quota.Layer p.plan.jp E :=
    Tier.mem_allowed (Tier.second p.plan.r) p.plan.hp p.plan.len E
  rw [layer,h,pack_weight]
  simp only [Quota.Layer,band,rest,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.mem_finRange,forall_const,front_count,back_count]

theorem targets (A B z : Nat) (outer : Quota.Part n)
    (h : p.plan.tp = outer :: ⟨coords loc,A+B⟩ :: (band p slot z ++
      (List.finRange m).map fun j => (⟨back p slot j,(back p slot j).length⟩ : Quota.Part n)))
    (E : Index n) (mem : E ∈ p.plan.ts) :
    suffixWeight (pack loc E) = A+B ∧
      ∀ j k, p.field (slot j k) = false → bitsOf E (slot j k) = true := by
  have layer : Quota.Layer p.plan.tp E :=
    (Tier.mem_allowed (Tier.target p.plan.r) p.plan.hp p.plan.len E).mp mem
  rw [h,Quota.Layer,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_append] at layer
  refine ⟨(pack_weight loc E).trans layer.2.1,?_⟩
  intro j k off
  have full := List.forall_mem_map.mp layer.2.2.2 j (List.mem_finRange j)
  exact List.countP_eq_length.mp full _ (List.mem_map.mpr
    ⟨k,List.mem_filter.mpr ⟨List.mem_finRange k,by simp [off]⟩,rfl⟩)

end MSSC.RAM.Flow.PanelK
