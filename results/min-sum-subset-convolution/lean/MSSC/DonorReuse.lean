import MSSC.DonorScalar

/-! Reuse the ordinary-suffix inputs for cells in a common translated
row. A left record is determined by its full address and free bits.
A right record needs only the free bits. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle

variable {n w d : Nat} (p : Part n) (i : Nat)
    (l l' : Join.Label n) (γ γ' : Mask.Addr (p.stage i).D.bits)
    (loc : Fin d → Fin w → Option (Fin n)) (A B m : Nat)

theorem leftOK_eq (right : l.2 = l'.2)
    (row : ∀ j, p.field j = true →
      pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D γ' l' j) :
    leftOK p i l γ loc A = leftOK p i l' γ' loc A := by
  funext x
  have same : agrees p.field x.2 (pivotBit (p.stage i).D (Mask.translate γ x.1) l) =
      agrees p.field x.2 (pivotBit (p.stage i).D (Mask.translate γ' x.1) l') := by
    rw [Bool.eq_iff_iff,agrees_iff,agrees_iff]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro hj
    rw [pivotBit_translate,pivotBit_translate,row j hj,right]
  rw [leftOK,leftOK,same]

theorem rightOK_eq (right : l.2 = l'.2) : rightOK p l loc B = rightOK p l' loc B := by
  funext x
  rw [rightOK,rightOK,right]

theorem scalar_ys_eq (right : l.2 = l'.2) :
    (scalar p i l γ loc A B m).ys = (scalar p i l' γ' loc A B m).ys := by
  simp only [scalar,rightOK_eq p l l' loc B right]

theorem scalar_eq (right : l.2 = l'.2)
    (row : ∀ j, p.field j = true →
      pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D γ' l' j) :
    scalar p i l γ loc A B m = scalar p i l' γ' loc A B m := by
  simp only [scalar,leftOK_eq p i l l' γ γ' loc A right row,rightOK_eq p l l' loc B right]

def freeSlots (F : Fin n → Bool) := (List.finRange n).filter (fun j => !F j)

def freeBits (F : Fin n → Bool) (x : Index n) :=
  (freeSlots F).filter (bitsOf x)

theorem mem_freeSlots (F : Fin n → Bool) (j : Fin n) :
    j ∈ freeSlots F ↔ F j = false := by simp [freeSlots]

theorem freeBits_inj {F : Fin n → Bool} {x y : Index n}
    (fixed : ∀ j, F j = true → bitsOf x j = bitsOf y j) (eq : freeBits F x = freeBits F y) :
    x = y := by
  apply index_ext
  intro j
  change bitsOf x j = bitsOf y j
  cases hj : F j with
  | true => exact fixed j hj
  | false =>
    have mem := (mem_freeSlots F j).mpr hj
    have h : j ∈ freeBits F x ↔ j ∈ freeBits F y := by rw [eq]
    apply Bool.eq_iff_iff.mpr
    simpa only [freeBits,List.mem_filter,mem,true_and] using h

theorem scalar_left_bound (choices : List (List (Fin n)))
    (cover : ∀ x ∈ (scalar p i l γ loc A B m).xs, freeBits p.field x.2 ∈ choices) :
    (scalar p i l γ loc A B m).xs.length ≤ 2^(p.maps i).bits * choices.length := by
  let P := scalar p i l γ loc A B m
  let code := fun x : Source (p.stage i).D => (x.1,freeBits p.field x.2)
  have nd : (P.xs.map code).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply P.left.imp_of_mem
    intro x y hx hy ne eq
    have addr : x.1 = y.1 := show (code x).1 = (code y).1 from congrArg Prod.fst eq
    apply ne
    refine Prod.ext addr (freeBits_inj (F:=p.field) ?_ (show (code x).2 = (code y).2 from congrArg Prod.snd eq))
    intro j hj
    rw [((scalar_left p i l γ loc A B (m:=m) x).mp hx).2.1 j hj,
      ((scalar_left p i l γ loc A B (m:=m) y).mp hy).2.1 j hj,addr]
  have inc : P.xs.map code ⊆ ((addresses (p.stage i).D.bits).flatMap fun α =>
      choices.map (Prod.mk α)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact List.mem_flatMap.mpr ⟨x.1,all_addresses _,List.mem_map.mpr ⟨_,cover x hx,rfl⟩⟩
  have bound := nd.length_le_of_subset inc
  simp only [List.length_map,List.length_flatMap,List.map_const',List.sum_replicate_nat,
    addresses_length] at bound
  exact bound

theorem scalar_right_bound (choices : List (List (Fin n)))
    (cover : ∀ y ∈ (scalar p i l γ loc A B m).ys, freeBits p.field y ∈ choices) :
    (scalar p i l γ loc A B m).ys.length ≤ choices.length := by
  let P := scalar p i l γ loc A B m
  have nd : (P.ys.map (freeBits p.field)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply P.right.imp_of_mem
    intro x y hx hy ne eq
    apply ne
    refine freeBits_inj ?_ eq
    intro j hj
    rw [((scalar_right p i l γ loc A B (m:=m) x).mp hx).2.1 j hj,
      ((scalar_right p i l γ loc A B (m:=m) y).mp hy).2.1 j hj]
  have bound := nd.length_le_of_subset (l₂:=choices) (by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact cover y hy)
  rw [List.length_map] at bound
  exact bound

private def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => subsets xs ++ (subsets xs).map (List.cons x)

private theorem subsets_length {α : Type} (xs : List α) :
    (subsets xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ,Nat.mul_two]

private theorem filter_mem {α : Type} (xs : List α) (f : α → Bool) :
    xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [subsets,List.mem_append,List.filter_cons]
    split
    · exact .inr (List.mem_map_of_mem ih)
    · exact .inl ih

theorem scalar_lengths :
    (scalar p i l γ loc A B m).xs.length ≤ 2^(p.maps i).bits * 2^(freeSlots p.field).length ∧
    (scalar p i l γ loc A B m).ys.length ≤ 2^(freeSlots p.field).length := by
  rw [← subsets_length]
  exact ⟨scalar_left_bound p i l γ loc A B m _ (fun _ _ => filter_mem ..),
    scalar_right_bound p i l γ loc A B m _ (fun _ _ => filter_mem ..)⟩

/-- With one occurrence per free coordinate, the two prescribed
suffix weights reduce the number of patterns to binomial coefficients. -/
theorem scalar_layer_lengths (all : Ordinary loc p.field) (nd : (coords loc).Nodup) :
    (scalar p i l γ loc A B m).xs.length ≤
      2^(p.maps i).bits * Quota.ways (freeSlots p.field).length A ∧
    (scalar p i l γ loc A B m).ys.length ≤ Quota.ways (freeSlots p.field).length B := by
  have perm : (coords loc).Perm (freeSlots p.field) := by
    apply (List.perm_ext_iff_of_nodup nd
      (List.filter_sublist.nodup (List.nodup_finRange n))).mpr
    intro j
    change j ∈ coords loc ↔ j ∈ freeSlots p.field
    rw [mem_coords,mem_freeSlots]
    exact all j
  have hit (x : Index n) (k : Nat) (h : Kron.suffixWeight (pack loc x) = k) :
      freeBits p.field x ∈ Quota.rows (freeSlots p.field) k := by
    rw [pack_weight,perm.countP_eq,List.countP_eq_length_filter] at h
    exact Quota.mem_rows.mpr ⟨List.filter_sublist,h⟩
  rw [← Quota.rows_length,← Quota.rows_length]
  exact ⟨scalar_left_bound p i l γ loc A B m _ (fun x hx =>
    hit _ _ ((scalar_left p i l γ loc A B (m:=m) x).mp hx).2.2),
    scalar_right_bound p i l γ loc A B m _ (fun y hy =>
      hit _ _ ((scalar_right p i l γ loc A B (m:=m) y).mp hy).2.2)⟩

end MSSC.RAM.Flow.DonorK
