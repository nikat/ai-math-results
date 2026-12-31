import MSSC.PanelLayout

/-! Both input lists are direct products of binomial layers. On the
right the ordinary prefix is inserted after enumerating the product. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w : Nat} (F : Fin n → Bool) (J : Index n)
    (slot : Fin m → Fin s → Fin n) (loc : Fin d → Fin w → Option (Fin n))

variable (A B x y : Nat) (layout : Layout F slot loc)

def rightList := (inner slot loc B y).map (joinMask F (bitsOf J))

theorem rightList_length :
    (rightList F J slot loc B y).length =
      Quota.ways (coords loc).length B * (Quota.ways s y)^m := by
  rw [rightList,List.length_map,inner_length]

include layout

theorem rightList_exact (R : Index n) :
    R ∈ rightList F J slot loc B y ↔
      (∀ j, F j = true → bitsOf R j = bitsOf J j) ∧
        suffixWeight (pack loc R) = B ∧ ∀ j, population slot j R = y := by
  have step : R ∈ rightList F J slot loc B y ↔
      joinMask F (bitsOf J) R = R ∧ innerMask F R ∈ inner slot loc B y := by
    rw [rightList,List.mem_map]
    constructor
    · rintro ⟨E,he,rfl⟩
      refine ⟨(joinMask_eq ..).mpr (fun j hj => (joinMask_bit _ _ _ _).trans (ite_eq_left hj)),?_⟩
      rw [innerMask_join,((inner_mem F slot loc B y layout E).mp he).1]
      exact he
    · rintro ⟨eq,mem⟩
      exact ⟨_,mem,(joinMask_inner ..).trans eq⟩
  have idem : innerMask F (innerMask F R) = innerMask F R := by
    apply index_ext
    intro j
    change bitsOf (innerMask F (innerMask F R)) j = bitsOf (innerMask F R) j
    rw [innerMask_bit,innerMask_bit]
    cases F j <;> rfl
  simp only [step,joinMask_eq,inner_mem F slot loc B y layout,idem,true_and,
    layout.weight,layout.population]

theorem rightList_nodup : (rightList F J slot loc B y).Nodup := by
  rw [rightList,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (inner_nodup F slot loc B y layout).imp_of_mem
  intro a b ha hb ne eq
  have h := congrArg (innerMask F) eq
  rw [innerMask_join,innerMask_join,((inner_mem F slot loc B y layout a).mp ha).1,
    ((inner_mem F slot loc B y layout b).mp hb).1] at h
  exact ne h

def pieces : OrbitK.Pieces n F J where
  tails := inner slot loc A x
  right := rightList F J slot loc B y
  tn := inner_nodup F slot loc A x layout
  rn := rightList_nodup F J slot loc B y layout
  inner := fun E he => ((inner_mem F slot loc A x layout E).mp he).1
  agree := fun E he => ((rightList_exact F J slot loc B y layout E).mp he).1

end MSSC.RAM.Flow.PanelK
