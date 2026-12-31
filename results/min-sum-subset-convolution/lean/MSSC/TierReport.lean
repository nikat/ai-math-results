import MSSC.TierLists
import MSSC.ChooseCore

/-! The moving reports for a split can be counted by a structural
join at each mask address. Subdivision into probe cells preserves the
event multiset when the cells use the same map at the current trial. -/
namespace MSSC.Covering.Tier
open Mixed Join

variable {n : Nat} {B : Shape} {p : List Nat} {xs : List (Cut n)}
  {cells : List (ProbeCell n)} {i : Nat} (r : Roles) (m : MapSpec n)
  (Q : Nat) (X Y Z : Table n)

theorem split_prepared (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    Prepared r m (splitCuts n B p) (leftLists m (targets r n B p))
      (rightLists m (seconds r n B p)) :=
  prepared m (allowed_nodup _ hp len) (allowed_nodup _ hp len) (split_perm r hp len)

/-- Any duplicate-free key lists covering the common keys suffice. -/
theorem split_reports_keys (hp : (List.range n).Perm p) (len : B.flatten.length = n)
    (keys : Mask.Addr m.bits → List Nat)
    (nd : ∀ a ∈ addresses m.bits, (keys a).Nodup)
    (cover : ∀ a ∈ addresses m.bits, Covers m a (targets r n B p) (seconds r n B p) (keys a)) :
    m.reports r (splitCuts n B p) (fun x y z => ExactFilter.hit Q (X x+Y y-Z z)) =
      ((addresses m.bits).map fun a =>
        ((keys a).map (groupCount m a Q X Y Z (targets r n B p) (seconds r n B p))).sum).sum :=
  (reports_hits r m Q X Y Z _ _ _ (split_prepared r m hp len)).trans
    (joined_grouped m Q X Y Z _ _ keys nd cover)

theorem split_reports (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    m.reports r (splitCuts n B p) (fun x y z => ExactFilter.hit Q (X x+Y y-Z z)) =
      ((addresses m.bits).map fun a =>
        ((List.range (2^n)).map
          (groupCount m a Q X Y Z (targets r n B p) (seconds r n B p))).sum).sum :=
  split_reports_keys r m Q X Y Z hp len (fun _ => List.range (2^n))
    (fun _ _ => List.nodup_range) (fun a _ => cover_range m a _ _)

theorem moves_perm (same : ∀ c ∈ cells, c.masks i = m)
    (cover : (cells.flatMap ProbeCell.cuts).Perm xs) :
    (cells.flatMap (fun c => (c.masks i).allMoves r c.cuts)).Perm (m.allMoves r xs) := by
  have perm := cover.flatMap_right (m.enumerateCut r)
  rw [List.flatMap_assoc] at perm
  have eq : cells.flatMap (fun c => (c.masks i).allMoves r c.cuts) =
      cells.flatMap (fun c => m.allMoves r c.cuts) := by
    unfold List.flatMap
    apply congrArg List.flatten
    apply List.map_congr_left
    intro c hc
    rw [same c hc]
  rw [eq]
  exact perm

/-- The equality holds before any modular test, with repeated cuts
and repeated events counted according to their multiplicities. -/
theorem extras_perm (E : ProbeCell.Encode n) (same : ∀ c ∈ cells, c.masks i = m)
    (cover : (cells.flatMap ProbeCell.cuts).Perm xs) :
    (cells.flatMap (ProbeCell.extras r E i)).Perm ((m.allMoves r xs).map (ProbeCell.movedEvent E)) := by
  have perm := (moves_perm r m same cover).map (ProbeCell.movedEvent E)
  rw [List.map_flatMap] at perm
  exact perm

theorem reports_partition (test : Test n) (same : ∀ c ∈ cells, c.masks i = m)
    (cover : (cells.flatMap ProbeCell.cuts).Perm xs) :
    (cells.map fun c => (c.masks i).reports r c.cuts test).sum = m.reports r xs test := by
  have cnt := (moves_perm r m same cover).countP_eq (fun e => test e.L e.R e.T)
  rw [List.countP_flatMap] at cnt
  simp only [Function.comp_def,List.countP_eq_length_filter] at cnt
  exact cnt

theorem count_partition (E : ProbeCell.Encode n) (same : ∀ c ∈ cells, c.masks i = m)
    (cover : (cells.flatMap ProbeCell.cuts).Perm xs) :
    ExactFilter.count Q (ExactFilter.Readout.moving r E cells i) =
      m.reports r xs (ExactFilter.Readout.query E Q) := by
  rw [ExactFilter.Readout.count_reports]
  exact reports_partition r m _ same cover

theorem count_split_keys (hp : (List.range n).Perm p) (len : B.flatten.length = n)
    (same : ∀ c ∈ cells, c.masks i = m)
    (partition : (cells.flatMap ProbeCell.cuts).Perm (splitCuts n B p))
    (keys : Mask.Addr m.bits → List Nat)
    (nd : ∀ a ∈ addresses m.bits, (keys a).Nodup)
    (cover : ∀ a ∈ addresses m.bits, Covers m a (targets r n B p) (seconds r n B p) (keys a)) :
    ExactFilter.count Q (ExactFilter.Readout.moving r (event X Y Z) cells i) =
      ((addresses m.bits).map fun a =>
        ((keys a).map (groupCount m a Q X Y Z (targets r n B p) (seconds r n B p))).sum).sum :=
  (count_partition r m Q (event X Y Z) same partition).trans
    (split_reports_keys r m Q X Y Z hp len keys nd cover)

theorem count_split (hp : (List.range n).Perm p) (len : B.flatten.length = n)
    (same : ∀ c ∈ cells, c.masks i = m)
    (partition : (cells.flatMap ProbeCell.cuts).Perm (splitCuts n B p)) :
    ExactFilter.count Q (ExactFilter.Readout.moving r (event X Y Z) cells i) =
      ((addresses m.bits).map fun a =>
        ((List.range (2^n)).map
          (groupCount m a Q X Y Z (targets r n B p) (seconds r n B p))).sum).sum :=
  (count_partition r m Q (event X Y Z) same partition).trans
    (split_reports r m Q X Y Z hp len)

end MSSC.Covering.Tier
