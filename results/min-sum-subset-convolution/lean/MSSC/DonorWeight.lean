import MSSC.DonorScalar

/-! On a union of entire slices the suffix weights are the sums of
their quotas, common to all cells and to every stage of the split. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Covering.Tier Mixed

variable {n w d : Nat}

def hidden (F : Fin n → Bool) (f : List Tint → Nat) : List (Fin n) → Shape → Nat
  | _, [] => 0
  | xs, q::B =>
      (if (xs.take q.length).all F then 0 else f q) + hidden F f (xs.drop q.length) B

private theorem slice_weight {xs : List (Fin n)} {F : Fin n → Bool} {E : Index n} {a : Nat}
    (quota : xs.countP (bitsOf E) = a)
    (whole : ∀ i ∈ xs, ∀ j ∈ xs, F i = F j) :
    (xs.filter fun j => !F j).countP (bitsOf E) = if xs.all F then 0 else a := by
  split
  · rename_i all
    have eq : (xs.filter fun j => !F j) = [] :=
      List.filter_eq_nil_iff.mpr fun j hj => by simp [List.all_eq_true.mp all j hj]
    rw [eq,List.countP_nil]
  · rename_i some
    have eq : (xs.filter fun j => !F j) = xs := by
      apply List.filter_eq_self.mpr
      intro i hi
      have off : F i = false := Bool.eq_false_iff.mpr fun on =>
        some (List.all_eq_true.mpr fun j hj => (whole j hj i hi).trans on)
      simp [off]
    rw [eq,quota]

private theorem hidden_weight {xs : List (Fin n)} {F : Fin n → Bool}
    {E : Index n} {B : Shape} {f : List Tint → Nat}
    (layer : Quota.Layer (parts f xs B) E)
    (whole : ∀ u ∈ parts f xs B, ∀ i ∈ u.positions, ∀ j ∈ u.positions, F i = F j) :
    ((Quota.coordinates (parts f xs B)).filter fun j => !F j).countP (bitsOf E) =
      hidden F f xs B := by
  induction B generalizing xs with
  | nil => rfl
  | cons q B ih =>
    rw [parts,layer_cons] at layer
    rw [parts,List.forall_mem_cons] at whole
    rw [parts,Quota.coordinates,List.flatMap_cons,← Quota.coordinates,List.filter_append,
      List.countP_append,hidden,slice_weight layer.1 whole.1,ih layer.2 whole.2]

private theorem hidden_target (F : Fin n → Bool) (r : Roles) (xs : List (Fin n)) (B : Shape) :
    hidden F (target r) xs B = hidden F (first r) xs B + hidden F (second r) xs B := by
  induction B generalizing xs with
  | nil => rfl
  | cons q B ih =>
    rw [hidden,hidden,hidden,ih,target]
    split <;> omega

variable (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
    (loc : Fin d → Fin w → Option (Fin n))

def leftWeight := hidden p.field (first p.plan.r) (positions n p.plan.order) p.plan.B
def rightWeight := hidden p.field (second p.plan.r) (positions n p.plan.order) p.plan.B

theorem ordinary_of_perm {F : Fin n → Bool}
    (perm : (coords loc).Perm ((List.finRange n).filter fun j => !F j)) :
    Ordinary loc F := by
  intro j
  rw [← mem_coords,perm.mem_iff,List.mem_filter]
  simp

variable (whole : p.plan.Whole p.field)
    (perm : (coords loc).Perm ((List.finRange n).filter fun j => !p.field j))

include whole perm

theorem layer_weight (quota : List Tint → Nat) {E : Index n}
    (layer : Quota.Layer (slices quota n p.plan.B p.plan.order) E) :
    Kron.suffixWeight (pack loc E) =
      hidden p.field quota (positions n p.plan.order) p.plan.B := by
  have sub := (slices_perm quota p.plan.hp p.plan.len).filter fun j => !p.field j
  rw [pack_weight,(perm.trans sub.symm).countP_eq]
  apply hidden_weight layer
  intro u hu
  obtain ⟨v,hv,eq⟩ := parts_match quota (second p.plan.r) hu
  rw [←eq]
  exact whole v hv

theorem right_weight (y : Index n) (hy : y ∈ p.plan.js) :
    Kron.suffixWeight (pack loc y) = rightWeight p :=
  layer_weight p loc whole perm (second p.plan.r)
    ((mem_allowed _ p.plan.hp p.plan.len _).mp hy)

theorem target_weight (hl : l ∈ p.plan.cellKeys p.field) :
    Kron.suffixWeight (pack loc l.1) = leftWeight p + rightWeight p := by
  rw [layer_weight p loc whole perm (target p.plan.r) (p.plan.fiber_key hl).1,hidden_target]
  rfl

theorem scalar_query_whole (m : Nat) (hl : l ∈ p.plan.cellKeys p.field) :
    query p β k f g h i V l (scalar p i l γ loc (leftWeight p) (rightWeight p) m)
      unitTensor (emptyWord m) (pack loc l.1) =
      ↑(denseCount p β k f g h i V l) := by
  apply scalar_query p β k f g h i V l γ loc _ _ m hl (ordinary_of_perm loc perm)
    (target_weight p l loc whole perm hl)
  intro y hy
  exact right_weight p loc whole perm y ((mem_rights_js _ _ _ hl).mp hy).2.2

end MSSC.RAM.Flow.DonorK
