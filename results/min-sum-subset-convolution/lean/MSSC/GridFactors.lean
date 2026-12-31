import MSSC.GridSplit

/-! A scalar left stream factors into accepted mask addresses and
suffixes of the prescribed weight. Distinct mask addresses remain
distinct even when they produce identical donor values. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle DonorK

variable {n w d : Nat} (p : Part n) (i : Nat) (l : Join.Label n)
    (γ : Mask.Addr (p.stage i).D.bits) (F : Fin n → Bool)
    (loc : Fin d → Fin w → Option (Fin n)) (A B m : Nat)

def prefixList :=
  (addresses (p.stage i).D.bits).filter fun a =>
    (p.stage i).D.valid (mask (fun j =>
      p.field j && pivotBit (p.stage i).D (Mask.translate γ a) l j))

def suffixList :=
  (List.finRange (2^n)).filter fun E =>
    decide (innerMask F E = E ∧ Kron.suffixWeight (pack loc E) = A)

theorem mem_prefixList (a : Mask.Addr (p.stage i).D.bits) :
    a ∈ prefixList p i l γ ↔
      (p.stage i).D.valid (mask (fun j =>
        p.field j && pivotBit (p.stage i).D (Mask.translate γ a) l j)) = true := by
  rw [prefixList,List.mem_filter,and_iff_right (all_addresses a)]

theorem mem_suffixList (E : Index n) :
    E ∈ suffixList F loc A ↔ innerMask F E = E ∧ Kron.suffixWeight (pack loc E) = A := by
  rw [suffixList,List.mem_filter,decide_eq_true_eq,and_iff_right (List.mem_finRange E)]

theorem prefixList_nodup : (prefixList p i l γ).Nodup :=
  List.filter_sublist.nodup (addresses_nodup _)

theorem suffixList_nodup : (suffixList F loc A).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

theorem innerMask_idem (E : Index n) : innerMask F (innerMask F E) = innerMask F E := by
  apply index_ext
  intro j
  change bitsOf (innerMask F (innerMask F E)) j = bitsOf (innerMask F E) j
  simp only [innerMask_bit]
  cases F j <;> rfl

theorem factor_left
    (support : ∀ q ∈ p.plan.checks, ∀ j ∈ q.positions, p.field j = true)
    (all : Ordinary loc p.field) :
    ((prefixList p i l γ).flatMap fun a => (suffixList p.field loc A).map fun E =>
      (a,joinMask p.field (pivotBit (p.stage i).D (Mask.translate γ a) l) E)).Perm
      (scalar p i l γ loc A B m).xs := by
  let row (a : Mask.Addr (p.stage i).D.bits) := pivotBit (p.stage i).D (Mask.translate γ a) l
  apply Join.perm_of_nodup _ (scalar p i l γ loc A B m).left
  · rintro ⟨a,E⟩
    rw [scalar_left,List.mem_flatMap]
    constructor
    · rintro ⟨b,hb,hE⟩
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp hE
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      refine ⟨?_,?_,?_⟩
      · change (p.stage i).D.valid (joinMask p.field (row b) u) = true
        rw [joinMask_valid _ _ i p support]
        exact (mem_prefixList p i l γ b).mp hb
      · intro j hj
        exact (joinMask_bit p.field (row b) u j).trans (ite_eq_left hj)
      · change Kron.suffixWeight (pack loc (joinMask p.field (row b) u)) = A
        rw [joinMask_pack _ _ _ all]
        exact ((mem_suffixList p.field loc A u).mp hu).2
    · rintro ⟨valid,same,weight⟩
      have fix := (joinMask_eq p.field (row a) E).mpr same
      refine ⟨a,(mem_prefixList p i l γ a).mpr ?_,
        List.mem_map.mpr ⟨innerMask p.field E,(mem_suffixList _ _ _ _).mpr ?_,?_⟩⟩
      · exact (joinMask_valid (row a) E i p support).symm.trans
          ((congrArg (p.stage i).D.valid fix).trans valid)
      · exact ⟨innerMask_idem _ _,by rw [innerMask_pack _ _ all]; exact weight⟩
      · exact congrArg (Prod.mk a) ((joinMask_inner p.field (row a) E).trans fix)
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      apply (suffixList_nodup p.field loc A).imp_of_mem
      intro u v hu hv ne eq
      have h := congrArg (fun x => innerMask p.field x.2) eq
      simp only [innerMask_join,((mem_suffixList p.field loc A u).mp hu).1,
        ((mem_suffixList p.field loc A v).mp hv).1] at h
      exact ne h
    · apply (prefixList_nodup p i l γ).imp
      intro a b ne x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst eq)

theorem prefixList_length :
    (prefixList p i l γ).length ≤ 2^(p.maps i).bits :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (addresses_length _))

theorem factor_left_length
    (support : ∀ q ∈ p.plan.checks, ∀ j ∈ q.positions, p.field j = true)
    (all : Ordinary loc p.field) :
    (scalar p i l γ loc A B m).xs.length =
      (prefixList p i l γ).length * (suffixList p.field loc A).length := by
  rw [←(factor_left p i l γ loc A B m support all).length_eq,List.length_flatMap]
  simp only [List.length_map,List.map_const',List.sum_replicate_nat]

theorem suffixList_perm (perm : (coords loc).Perm (freeSlots F)) :
    (suffixList F loc A).Perm (Quota.patterns [⟨freeSlots F,A⟩]) := by
  let ps : List (Quota.Part n) := [⟨freeSlots F,A⟩]
  have eq : Quota.coordinates ps = freeSlots F := by simp [ps,Quota.coordinates]
  have nd : (Quota.coordinates ps).Nodup := by
    rw [eq]
    exact List.filter_sublist.nodup (List.nodup_finRange _)
  have uniq : (Quota.patterns ps).Nodup := by
    have v := Quota.sumProducts_nodup nd
    rw [← Quota.patterns_values nd,List.nodup_iff_pairwise_ne,List.pairwise_map] at v
    exact v.imp (fun ne h => ne (congrArg Fin.val h))
  apply Join.perm_of_nodup (suffixList_nodup F loc A) uniq
  intro E
  have clear : innerMask F E = E ↔ ∀ j, bitsOf E j = true → F j = false := by
    constructor
    · intro e j hj
      have hb := innerMask_bit F E j
      rw [e,hj] at hb
      cases v : F j <;> simp [v] at hb ⊢
    · intro h
      apply index_ext
      intro j
      change bitsOf (innerMask F E) j = bitsOf E j
      rw [innerMask_bit]
      cases v : bitsOf E j with
      | false => simp
      | true => rw [h j v]; rfl
  rw [mem_suffixList,clear,pack_weight,perm.countP_eq,Quota.mem_patterns nd,Quota.Realizes,eq]
  simp only [ps,mem_freeSlots,List.forall_mem_singleton]

theorem suffixList_length (perm : (coords loc).Perm (freeSlots F)) :
    (suffixList F loc A).length = Quota.ways (freeSlots F).length A := by
  rw [(suffixList_perm F loc A perm).length_eq,Quota.patterns,List.length_map,
    Quota.sumProducts_length]
  simp [Quota.Part.piece,Quota.Piece.count,Quota.weights]

end MSSC.RAM.Flow.GridK
