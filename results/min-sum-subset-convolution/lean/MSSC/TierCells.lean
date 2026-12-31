import MSSC.TierPlan
import MSSC.TierReport

/-! Partition a split into probe cells. Each key records the full
target and the restriction of the second operand to the coordinates
seen by the masks. Only keys with at least one cut are emitted. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota Join

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)

def cellKey (x : Cut n) : Label n :=
  let z := recipient s.r x
  (z.1,mask (fun j => F j && bitsOf z.2 j))

def cellKeys := (s.cuts.map (s.cellKey F)).eraseDups

def cellCuts (k : Label n) := s.cuts.filter (fun x => decide (s.cellKey F x = k))

def cell (k : Label n) : ProbeCell n :=
  ⟨s.cellCuts F k,opened k,maps,k.2⟩

def cells := (s.cellKeys F).map (s.cell F opened maps)

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  suffices ∀ acc : List α, acc.Nodup →
      (List.eraseDupsBy.loop (· == ·) xs acc).Nodup from this [] (by simp)
  induction xs with
  | nil =>
    intro acc nd
    rw [List.eraseDupsBy.loop,List.nodup_iff_pairwise_ne,List.pairwise_reverse]
    exact nd.imp (fun ne => Ne.symm ne)
  | cons x xs ih =>
    intro acc nd
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ nd
    · rename_i missing
      apply ih
      refine List.nodup_cons.mpr ⟨fun h => ?_,nd⟩
      have eq : acc.any (fun y => x == y) = true :=
        List.any_eq_true.mpr ⟨x,h,by simp⟩
      rw [eq] at missing
      contradiction

theorem cellKeys_nodup : (s.cellKeys F).Nodup := eraseDups_nodup _

theorem mem_cellKeys {k : Label n} :
    k ∈ s.cellKeys F ↔ ∃ x ∈ s.cuts, s.cellKey F x = k := by
  rw [cellKeys,List.mem_eraseDups,List.mem_map]

theorem mem_cellCuts {k : Label n} {x : Cut n} :
    x ∈ s.cellCuts F k ↔ x ∈ s.cuts ∧ s.cellKey F x = k := by
  rw [cellCuts,List.mem_filter,decide_eq_true_eq]

theorem cellCuts_nodup (k : Label n) : (s.cellCuts F k).Nodup :=
  List.filter_sublist.nodup (splitCuts_nodup s.hp s.len)

theorem cellCuts_nonempty {k : Label n} (hk : k ∈ s.cellKeys F) :
    (s.cellCuts F k) ≠ [] := by
  obtain ⟨x,hx,eq⟩ := (s.mem_cellKeys F).mp hk
  exact List.ne_nil_of_mem ((s.mem_cellCuts F).mpr ⟨hx,eq⟩)

theorem mem_cells {c : ProbeCell n} :
    c ∈ s.cells F opened maps ↔ ∃ k ∈ s.cellKeys F, s.cell F opened maps k = c :=
  List.mem_map

theorem cells_perm : ((s.cells F opened maps).flatMap ProbeCell.cuts).Perm s.cuts := by
  rw [cells,List.flatMap_map]
  change ((s.cellKeys F).flatMap (s.cellCuts F)).Perm s.cuts
  apply perm_of_nodup _ (splitCuts_nodup s.hp s.len)
  · intro x
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨k,_,hx⟩
      exact ((s.mem_cellCuts F).mp hx).1
    · intro hx
      exact ⟨_,(s.mem_cellKeys F).mpr ⟨x,hx,rfl⟩,(s.mem_cellCuts F).mpr ⟨hx,rfl⟩⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun k _ => s.cellCuts_nodup F k,?_⟩
    apply (s.cellKeys_nodup F).imp
    intro u v ne x hx y hy eq
    subst y
    exact ne (((s.mem_cellCuts F).mp hx).2.symm.trans ((s.mem_cellCuts F).mp hy).2)

theorem cells_nodup : (s.cells F opened maps).Nodup := by
  rw [cells,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (s.cellKeys_nodup F).imp_of_mem
  intro u v hu _ ne eq
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (s.cellCuts_nonempty F hu)
  have hv : x ∈ (s.cell F opened maps v).cuts := by rw [←eq]; exact hx
  exact ne (((s.mem_cellCuts F).mp hx).2.symm.trans ((s.mem_cellCuts F).mp hv).2)

theorem cells_length : (s.cells F opened maps).length ≤ s.cuts.length := by
  rw [cells,List.length_map]
  exact Nat.le_trans ((s.cellKeys_nodup F).length_le_of_subset
    (fun _ h => List.mem_eraseDups.mp h)) (Nat.le_of_eq (List.length_map _))

variable {F opened maps} {c : ProbeCell n} {x : Cut n}

theorem cells_nonempty (hc : c ∈ s.cells F opened maps) : c.cuts ≠ [] := by
  obtain ⟨k,hk,rfl⟩ := (s.mem_cells F opened maps).mp hc
  exact s.cellCuts_nonempty F hk

theorem cells_masks (hc : c ∈ s.cells F opened maps) : c.masks = maps := by
  obtain ⟨_,_,rfl⟩ := (s.mem_cells F opened maps).mp hc
  rfl

theorem cells_access (hc : c ∈ s.cells F opened maps) (hx : x ∈ c.cuts) :
    x ∈ s.cuts ∧ c = s.cell F opened maps (s.cellKey F x) := by
  obtain ⟨k,_,rfl⟩ := (s.mem_cells F opened maps).mp hc
  obtain ⟨mem,eq⟩ := (s.mem_cellCuts F).mp hx
  exact ⟨mem,congrArg (s.cell F opened maps) eq.symm⟩

theorem cells_opened (hc : c ∈ s.cells F opened maps) (hx : x ∈ c.cuts) :
    c.opened = opened (s.cellKey F x) := by
  rw [(s.cells_access hc hx).2]
  rfl

theorem cells_mem_iff (hc : c ∈ s.cells F opened maps) (hx : x ∈ c.cuts) (y : Cut n) :
    y ∈ c.cuts ↔ y ∈ s.cuts ∧ s.cellKey F y = s.cellKey F x := by
  rw [(s.cells_access hc hx).2]
  exact s.mem_cellCuts F

theorem cells_target (hc : c ∈ s.cells F opened maps) (hx : x ∈ c.cuts)
    {y : Cut n} (hy : y ∈ c.cuts) : (recipient s.r y).1 = (recipient s.r x).1 :=
  show (s.cellKey F y).1 = (s.cellKey F x).1 from
    congrArg Prod.fst ((s.cells_mem_iff hc hx y).mp hy).2

theorem cells_bit (hc : c ∈ s.cells F opened maps) (hx : x ∈ c.cuts) (j : Fin n) :
    bitsOf c.J j = (F j && bitsOf (recipient s.r x).2 j) := by
  rw [(s.cells_access hc hx).2]
  exact mask_bit _ _

theorem cells_fits (valid : ∀ i E, (maps i).valid E = true ↔ Layer s.checks E)
    (support : ∀ i a j, (maps i).D a j = true → F j = true)
    (hc : c ∈ s.cells F opened maps) (i : Nat) : (maps i).Fits s.r c.cuts c.J := by
  intro x hx
  refine ⟨(valid i _).mpr (split_checks s.r s.hp s.len s.sub x (s.cells_access hc hx).1),?_⟩
  intro a j hj
  rw [s.cells_bit hc hx j,support i a j hj,Bool.true_and]
  rfl

variable (F opened maps)

theorem count_cells (Q : Nat) (X Y Z : Table n) {i : Nat} (same : maps i = s.D) :
    ExactFilter.count Q (ExactFilter.Readout.moving s.r (event X Y Z) (s.cells F opened maps) i) =
      ((addresses s.D.bits).map fun a =>
        ((List.range (2^n)).map (groupCount s.D a Q X Y Z s.ts s.js)).sum).sum :=
  count_split s.r s.D Q X Y Z s.hp s.len
    (fun _ hc => by rw [s.cells_masks hc,same]) (s.cells_perm F opened maps)

end MSSC.Covering.Tier.Plan
