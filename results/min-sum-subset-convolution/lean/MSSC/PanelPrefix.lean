import MSSC.PanelFamily

/-! Split the active labels by the outer mask of their right operand.
Each prefix has the prescribed weight. Regrouping retains multiplicity
both within a split and across repeated splits. -/
namespace MSSC.RAM.Flow.PanelK.Design
open Covering Covering.Bundle GridK LetterK

variable {n m d w s r i : Nat} {L : Spec s r} {p : Part n} {U : Design n m d w L}

def prefixLabels (F : Fin n → Bool) (J : Index n) (p : Part n) :=
  p.keys.filter fun l => decide (outerMask F l.2 = J)

theorem prefix_agrees {l : Join.Label n} (hl : l ∈ prefixLabels U.F U.J p) : U.Agrees l := by
  have eq := of_decide_eq_true (List.mem_filter.mp hl).2
  intro j hj
  rw [←eq,outerMask_bit,hj,Bool.true_and]

theorem Split.prefix_mem (S : U.Split p i)
    (h : S.second.positions.Perm ((List.finRange n).filter U.F)) :
    ∀ l ∈ p.keys, outerMask U.F l.2 ∈ slice S.second.quota U.F := by
  intro l hl
  obtain ⟨y,hy,agree⟩ := (recipient p l hl).2
  have quota := ((seconds p U.slot U.loc U.B L.q U.tail S.second S.right y).mp hy).1
  apply (mem_slice ..).mpr
  constructor
  · intro j hj
    rw [outerMask_bit] at hj
    exact (Bool.and_eq_true _ _ |>.mp hj).1
  · rw [OrbitK.wt,←quota,h.countP_eq,List.countP_filter]
    apply List.countP_congr
    intro j _
    rw [outerMask_bit]
    cases on : U.F j with
    | false => simp
    | true => simp [outer_eq p U.F l S.extend y agree j on]

private theorem singletons (xs : List (Index n)) :
    (xs.map fun x => [x]).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.flatten_cons,ih]; rfl

theorem prefix_perm_of_mem (F : Fin n → Bool) (q : Nat) (p : Part n)
    (mem : ∀ l ∈ p.keys, outerMask F l.2 ∈ slice q F) :
    ((slice q F).flatMap fun J => prefixLabels F J p).Perm p.keys := by
  have perm := OrbitK.filter_groups_perm ((slice q F).map fun J => [J])
    (by rw [singletons]; exact slice_nodup q F) p.keys (fun l => outerMask F l.2)
    (by rw [singletons]; exact mem)
  simpa only [List.flatMap_map,List.mem_singleton,prefixLabels] using perm

theorem Split.prefix_perm (S : U.Split p i)
    (h : S.second.positions.Perm ((List.finRange n).filter U.F)) :
    ((slice S.second.quota U.F).flatMap fun J => prefixLabels U.F J p).Perm p.keys :=
  prefix_perm_of_mem _ _ _ (S.prefix_mem h)

theorem prefixes_perm_of_mem (F : Fin n → Bool) (q : Nat) (ps : List (Part n))
    (mem : ∀ p ∈ ps, ∀ l ∈ p.keys, outerMask F l.2 ∈ slice q F) :
    ((slice q F).flatMap fun J => ps.flatMap fun p =>
      (prefixLabels F J p).map (Prod.mk p)).Perm
        (ps.flatMap fun p => p.keys.map (Prod.mk p)) :=
  permute_batches (slice q F) ps Part.keys (prefixLabels F)
    (fun p hp => prefix_perm_of_mem F q p (mem p hp))

theorem prefixes_perm_shared (F : Fin n → Bool) (i q : Nat) (ps : List (Part n))
    (same : ∀ p ∈ ps, ∃ (U : Design n m d w L) (S : U.Split p i), U.F = F ∧
      S.second.positions.Perm ((List.finRange n).filter F) ∧ S.second.quota = q) :
    ((slice q F).flatMap fun J => ps.flatMap fun p =>
      (prefixLabels F J p).map (Prod.mk p)).Perm
        (ps.flatMap fun p => p.keys.map (Prod.mk p)) := by
  apply prefixes_perm_of_mem
  intro p hp
  obtain ⟨U,S,rfl,h,rfl⟩ := same p hp
  exact S.prefix_mem h

theorem prefixes_perm (U : Design n m d w L) (i q : Nat) (ps : List (Part n))
    (same : ∀ p ∈ ps, ∃ S : U.Split p i,
      S.second.positions.Perm ((List.finRange n).filter U.F) ∧ S.second.quota = q) :
    ((slice q U.F).flatMap fun J => ps.flatMap fun p =>
      (prefixLabels U.F J p).map (Prod.mk p)).Perm
        (ps.flatMap fun p => p.keys.map (Prod.mk p)) := by
  apply prefixes_perm_shared (m:=m) (d:=d) (w:=w) (L:=L) U.F i
  intro p hp
  obtain ⟨S,h,quota⟩ := same p hp
  exact ⟨U,S,rfl,h,quota⟩

end MSSC.RAM.Flow.PanelK.Design
