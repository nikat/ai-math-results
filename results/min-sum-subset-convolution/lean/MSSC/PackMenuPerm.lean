import MSSC.PackMenu

/-! For every choice of the first three codes the core orders and
the unused positions together are a permutation of all positions. -/
namespace MSSC.Edition2.Rows
open Covering

theorem merge_flat {A B : Type} (f g : A → List B) (xs : List A) :
    ((xs.flatMap f) ++ (xs.flatMap g)).Perm (xs.flatMap (fun a => f a++g a)) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    exact (weave ..).trans (ih.append_left _)

theorem flat_perm {A B : Type} {f g : A → List B} (xs : List A)
    (h : ∀ a ∈ xs, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact (h a List.mem_cons_self).append
      (ih (fun u h' => h u (List.mem_cons_of_mem _ h')))

theorem cancel {A : Type} [DecidableEq A] {u v w : List A} (eq : (u++v).Perm (u++w)) :
    v.Perm w := by
  apply List.perm_iff_count.mpr
  intro c
  have h := eq.count_eq c
  rw [List.count_append,List.count_append] at h
  omega

namespace Deck
variable (d : Deck) (x z y : Nat)

theorem input_perm :
    ((List.range d.s).flatMap (d.input x z) ++
      (d.drop z).flatMap (column d.q d.R (digit d.q x))).Perm (List.range (d.R*d.q)) := by
  have e := congrArg (List.flatMap (column d.q d.R (digit d.q x)))
    (range_get (d.keep z) (d.keep_length z))
  rw [List.flatMap_map] at e
  unfold input
  rw [e,← List.flatMap_append,keep,drop,List.take_append_drop]
  exact ((front_perm ..).flatMap_right _).trans (column_perm _ _ _ (fun _ _ => digit_lt d.pos _ _))

theorem group_perm :
    ((d.group x z y).order ++ d.unused x z y).Perm (List.range d.n) := by
  have a := Pieces.collect_order ((List.range d.s).map (d.pieces x z y))
  rw [List.flatMap_map] at a
  simp only [pieces,Pieces.cut_order] at a
  let c := d.core.size d.H
  have b := merge_flat (fun i => (d.row x z y i).take c)
    (fun i => (d.row x z y i).drop c) (List.range d.s)
  simp only [List.take_append_drop] at b
  have h := (a.append_right _).trans (b.trans
    (flat_perm (List.range d.s) (fun i _ => (d.row_perm x z y i).symm)))
  have left := (h.append_right _).trans (d.input_perm x z)
  have le : d.R*d.q ≤ d.n := d.lo
  conv => rhs; rw [← Nat.add_sub_of_le le,List.range_add]
  rw [unused,← List.append_assoc,← List.append_assoc]
  exact left.append_right _

theorem unused_length : (d.unused x z y).length = d.E := by
  have h := (d.group_perm x z y).length_eq
  rw [List.length_append,List.length_range,group,(Pieces.collect_order _).length_eq,
    List.flatMap_map] at h
  have len (i : Nat) : (d.pieces x z y i).order.length = d.core.size d.H := by
    rw [pieces,Pieces.cut_order,List.length_take,d.row_len,Nat.min_eq_left d.good_size]
  rw [List.length_flatMap] at h
  simp only [len] at h
  rw [← sum_map,sum_const] at h
  unfold E
  omega

theorem unused_hit (f : Nat → Tint)
    (hit : ((List.range d.n).map f).Perm (d.t.all d.H))
    (core : (d.group x z y).Good d.used d.H f) :
    ((d.unused x z y).map f).Perm (d.extra.all d.H) := by
  have h := ((d.group_perm x z y).map f).trans (hit.trans (d.used_le.parts d.H).symm)
  rw [List.map_append] at h
  exact cancel (((core.order.flatten_perm.symm).append_right _).trans h)

end Deck
end MSSC.Edition2.Rows
