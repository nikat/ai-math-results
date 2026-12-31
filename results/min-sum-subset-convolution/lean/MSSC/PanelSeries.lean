import MSSC.PanelBatch
import MSSC.PanelPrefix

/-! Build every group for every admissible outer right prefix. The
permutation proof counts occurrences across both indices and all splits. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

namespace Design
variable {K : Nat} {U : Design n m (m/K+1) w L} (S : U.Split p i)

def withJ (U : Design n m d w L) (J : Index n) := {U with J := J}

def Split.atJ (J : Index n) : (U.withJ J).Split p i :=
  ⟨S.extend,S.suffix,S.extract,S.split,S.localField,S.action,S.checks,S.second,
    S.observed,S.right,S.target,S.full⟩

structure Series (quota : Nat) where
  parts : List (Part n)
  pick : Part n → Fin m → Fin r
  shared : ∀ q ∈ parts, ∃ V : U.Split q i, Common S V ∧ V.split = pick q ∧
    V.second.positions.Perm ((List.finRange n).filter U.F) ∧ V.second.quota = quota

namespace Series
variable {S} {quota : Nat} (Y : Series S quota)

def family (J : Index n) : Family (S.atJ J) where
  parts := Y.parts
  xs := prefixLabels U.F J
  pick := Y.pick
  sub := fun _ _ _ h => (List.mem_filter.mp h).1
  agrees := fun _ _ _ h => prefix_agrees h
  shared := by
    intro q hq
    obtain ⟨V,common,split,_,_⟩ := Y.shared q hq
    exact ⟨V.atJ J,⟨common.bits,common.extract,common.same⟩,split⟩

variable (ptr : Index n → List (Index n) → Ports)

def allTasks := (slice quota U.F).flatMap fun J => (Y.family J).tasks (ptr J)

theorem all_perm :
    ((Y.allTasks ptr).flatMap fun P => P.parts.flatMap fun q =>
      (P.labels q).map (Prod.mk q)).Perm
        (Y.parts.flatMap fun q => q.keys.map (Prod.mk q)) := by
  rw [allTasks,List.flatMap_assoc]
  refine List.Perm.trans ?_ (prefixes_perm U i quota Y.parts (by
    intro q hq
    obtain ⟨V,_,_,perm,eq⟩ := Y.shared q hq
    exact ⟨V,perm,eq⟩))
  generalize slice quota U.F = js
  induction js with
  | nil => exact .refl _
  | cons J js ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact ((Y.family J).tasks_perm (ptr J)).append ih

end Series
end Design
end MSSC.RAM.Flow.PanelK
