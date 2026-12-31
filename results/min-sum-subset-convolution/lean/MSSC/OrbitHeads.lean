import MSSC.MosaicLayout

/-! Enumerate the outer row labels separately at each mask address.
Applying the same shift twice recovers a label supported on the outer field. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering MosaicK GridK DonorK

variable {n : Nat} (F : Fin n → Bool) (D : MapSpec n) (J : Index n)
    (pool : List (Index n)) (ok : Index n → Bool)

theorem outer_recover (a : Head n D.bits) :
    outerMask F (MosaicK.recover F D J a) = MosaicK.recover F D J a := by
  apply index_ext
  intro j
  change bitsOf (outerMask F (MosaicK.recover F D J a)) j = bitsOf (MosaicK.recover F D J a) j
  rw [outerMask_bit,recover_bit]
  cases F j <;> rfl

theorem recover_twice (a : Head n D.bits) :
    MosaicK.recover F D J (a.1,MosaicK.recover F D J a) = outerMask F a.2 := by
  apply index_ext
  intro j
  change bitsOf (MosaicK.recover F D J (a.1,MosaicK.recover F D J a)) j = bitsOf (outerMask F a.2) j
  simp only [recover_bit,outerMask_bit]
  cases F j <;> cases bitsOf J j <;> cases D.D a.1 j <;> cases bitsOf a.2 j <;> rfl

private def shiftHead (a : Head n D.bits) : Head n D.bits := (a.1,MosaicK.recover F D J a)

def heads : List (Head n D.bits) :=
  (((addresses D.bits).flatMap fun α => pool.map (Prod.mk α)).map (shiftHead F D J)).filter
    (fun a => ok a.2)

private theorem unshift (outer : ∀ B ∈ pool, outerMask F B = B)
    (a : Head n D.bits) (ha : a ∈ (addresses D.bits).flatMap fun α => pool.map (Prod.mk α)) :
    shiftHead F D J (shiftHead F D J a) = a := by
  obtain ⟨α,_,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
  exact Prod.ext rfl ((recover_twice F D J (α,B)).trans (outer B hB))

theorem heads_exact (outer : ∀ B ∈ pool, outerMask F B = B) (a : Head n D.bits) :
    a ∈ heads F D J pool ok ↔ outerMask F a.2 = a.2 ∧ ok a.2 = true ∧ MosaicK.recover F D J a ∈ pool := by
  rw [heads,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,test⟩
    obtain ⟨α,_,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
    refine ⟨outer_recover F D J (α,B),test,?_⟩
    rw [shiftHead,recover_twice,outer B hB]
    exact hB
  · rintro ⟨fixed,test,mem⟩
    exact ⟨⟨(a.1,MosaicK.recover F D J a),
      List.mem_flatMap.mpr ⟨a.1,all_addresses _,List.mem_map.mpr ⟨_,mem,rfl⟩⟩,
      Prod.ext rfl ((recover_twice F D J a).trans fixed)⟩,test⟩

theorem heads_nodup (outer : ∀ B ∈ pool, outerMask F B = B) (nd : pool.Nodup) :
    (heads F D J pool ok).Nodup := by
  unfold heads
  apply List.filter_sublist.nodup
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (product_nodup (addresses_nodup D.bits) nd).imp_of_mem
  intro a b ha hb ne eq
  apply ne
  rw [←unshift F D J pool outer a ha,eq,unshift F D J pool outer b hb]

theorem heads_length : (heads F D J pool ok).length ≤ 2^D.bits * pool.length := by
  unfold heads
  refine Nat.le_trans (List.length_filter_le ..) ?_
  simp only [List.length_map,List.length_flatMap,List.map_const',List.sum_replicate_nat,
    addresses_length,Nat.le_refl]

end MSSC.RAM.Flow.OrbitK
