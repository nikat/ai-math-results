import MSSC.LetterRightEngine
import MSSC.SplitCover
import MSSC.Jobs

/-! Turn each selected local order into a field on one letter. The
front and back coordinate lists agree with the prescribed two slices
up to permutations. No restriction on the mask action is needed for
this construction. -/
namespace MSSC.RAM.Flow.LetterK
open Covering MosaicK

private theorem fin_values (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange,List.getElem_range]
  rfl

private theorem field_lists {n : Nat} {pre suf : List Nat}
    (hp : (List.range n).Perm (pre ++ suf)) :
    pre.Perm (((List.finRange n).filter fun j => decide (j.val ∈ pre)).map Fin.val) ∧
    suf.Perm (((List.finRange n).filter fun j => !decide (j.val ∈ pre)).map Fin.val) := by
  let f := fun j : Nat => decide (j ∈ pre)
  let g := fun j : Nat => !f j
  have apart := (List.nodup_append.mp (hp.nodup List.nodup_range)).2.2
  have on : ∀ j ∈ pre, f j = true := fun j h => decide_eq_true h
  have off : ∀ j ∈ suf, ¬ f j = true := fun j h e => apart j (of_decide_eq_true e) j h rfl
  have a := hp.symm.filter f
  have b := hp.symm.filter g
  rw [List.filter_append,List.filter_eq_self.mpr on,List.filter_eq_nil_iff.mpr off,
    List.append_nil,←fin_values n,List.filter_map] at a
  have nog : ∀ j ∈ pre, ¬ g j = true := fun j h => by simp [g,on j h]
  have yesg : ∀ j ∈ suf, g j = true := fun j h => by simp [g,off j h]
  rw [List.filter_append,List.filter_eq_nil_iff.mpr nog,List.filter_eq_self.mpr yesg,
    List.nil_append,←fin_values n,List.filter_map] at b
  exact ⟨a,b⟩

variable (Z X : List Tint)

def coverField (i : Fin (splitCover [Z,X]).length) (k : Fin (Z.length+X.length)) : Bool :=
  decide (k.val ∈ ((splitCover [Z,X]).get i).take Z.length)

theorem cover_order (i : Fin (splitCover [Z,X]).length) :
    (List.range (Z.length+X.length)).Perm ((splitCover [Z,X]).get i) := by
  have h := (splitCover_spec [Z,X]).2.1 _ (List.get_mem _ i)
  simpa [slots] using h

theorem cover_lists (i : Fin (splitCover [Z,X]).length) :
    let p := (splitCover [Z,X]).get i
    (p.take Z.length).Perm (((List.finRange _).filter (coverField Z X i)).map Fin.val) ∧
    (p.drop Z.length).Perm (((List.finRange _).filter fun k => !coverField Z X i k).map Fin.val) := by
  apply field_lists
  rw [List.take_append_drop]
  exact cover_order Z X i

def coverIndex {Z X : List Tint} {p : List Nat} (hp : p ∈ splitCover [Z,X]) :
    Fin (splitCover [Z,X]).length :=
  ⟨(splitCover [Z,X]).idxOf p,List.idxOf_lt_length_iff.mpr hp⟩

theorem coverIndex_order {Z X : List Tint} {p : List Nat} (hp : p ∈ splitCover [Z,X]) :
    (splitCover [Z,X]).get (coverIndex hp) = p :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp)

theorem coverIndex_lists {Z X : List Tint} {p : List Nat} (hp : p ∈ splitCover [Z,X]) :
    (p.take Z.length).Perm
      (((List.finRange _).filter (coverField Z X (coverIndex hp))).map Fin.val) ∧
    (p.drop Z.length).Perm
      (((List.finRange _).filter fun k => !coverField Z X (coverIndex hp) k).map Fin.val) := by
  simpa only [coverIndex_order hp] using cover_lists Z X (coverIndex hp)

theorem coverField_perm {Z X : List Tint} {p : List Nat} (hp : p ∈ splitCover [Z,X]) :
    ∃ i, (p.take Z.length).Perm (((List.finRange _).filter (coverField Z X i)).map Fin.val) ∧
      (p.drop Z.length).Perm (((List.finRange _).filter fun k => !coverField Z X i k).map Fin.val) :=
  ⟨coverIndex hp,coverIndex_lists hp⟩

private theorem read_values {α : Type} [Inhabited α] {n : Nat} (v : Fin n → α)
    (ks : List (Fin n)) :
    readOrder (ks.map Fin.val) ((List.finRange n).map v) = ks.map v := by
  rw [readOrder,List.map_map]
  apply List.map_congr_left
  intro k _
  have hk : k.val < ((List.finRange n).map v).length := by simp
  simp only [Function.comp_apply,List.getElem?_eq_getElem hk,Option.getD_some,List.getElem_map,
    List.getElem_finRange]
  rfl

theorem coverIndex_read {α : Type} [Inhabited α] {Z X : List Tint} {p : List Nat}
    (hp : p ∈ splitCover [Z,X]) (v : Fin (Z.length+X.length) → α) :
    let word := readOrder p ((List.finRange _).map v)
    (word.take Z.length).Perm (((List.finRange _).filter (coverField Z X (coverIndex hp))).map v) ∧
    (word.drop Z.length).Perm
      (((List.finRange _).filter fun k => !coverField Z X (coverIndex hp) k).map v) := by
  obtain ⟨pre,suf⟩ := coverIndex_lists hp
  let g := fun j : Nat => ((List.finRange _).map v)[j]?.getD default
  have transfer {xs : List Nat} {ks : List (Fin (Z.length+X.length))}
      (h : xs.Perm (ks.map Fin.val)) : (xs.map g).Perm (ks.map v) :=
    (h.map g).trans (List.Perm.of_eq (read_values v ks))
  change ((p.map g).take Z.length).Perm _ ∧ ((p.map g).drop Z.length).Perm _
  rw [← List.map_take,← List.map_drop]
  exact ⟨transfer pre,transfer suf⟩

theorem cover_weight (i : Fin (splitCover [Z,X]).length) :
    OrbitK.wt (coverField Z X i) = Z.length := by
  have len := (cover_lists Z X i).1.length_eq
  rw [List.length_map,List.length_take,←(cover_order Z X i).length_eq,List.length_range,
    Nat.min_eq_left (Nat.le_add_right ..)] at len
  rw [OrbitK.wt,List.countP_eq_length_filter]
  exact len.symm

variable (R t : Nat)

def coverSpec (rows : 0 < R) (action : Mask.Addr t → Fin (splitCover [Z,X]).length →
    Fin (Z.length+X.length) → Bool) :
    Spec (Z.length+X.length) (splitCover [Z,X]).length where
  R := R
  t := t
  h := Z.length
  need := Z.count 0
  q := Z.count 1
  x := Z.count 0+X.count 0
  y := Z.count 1+X.count 1
  field := coverField Z X
  action := action
  uniform := cover_weight Z X
  rows := rows
  splits := splitCover_pos _
  fit := List.count_le_length
  fst := Nat.add_le_add List.count_le_length List.count_le_length
  snd := Nat.add_le_add List.count_le_length List.count_le_length

theorem coverEngine (rows : 0 < R) (action : Mask.Addr t → Fin (splitCover [Z,X]).length →
    Fin (Z.length+X.length) → Bool) (noThird : X.count 2 = 0)
    (zero : ∀ i k, action (Mask.zeroAddr t) i k = false) (w digit : Nat) (pos : 0 < digit) :
    let L := coverSpec Z X R t rows action
    ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
        (Z.length+X.length) (splitCover [Z,X]).length 1 L.oneCopyBudget w digit,
      E.T = L.T ∧ E.plan = L.oneCopyPlan := by
  apply Spec.engine_oneCopy _ _ (X.count 1) _ _ rfl zero w digit pos
  · change Z.count 0 + Z.count 1 ≤ Z.length
    have := count_total Z
    omega
  · change X.count 1 ≤ Z.length+X.length-Z.length
    have := count_total X
    omega
  · change Z.count 0 + X.count 0 = Z.count 0 + (Z.length+X.length-Z.length-X.count 1)
    have := count_total X
    omega

end MSSC.RAM.Flow.LetterK
