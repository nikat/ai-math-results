import MSSC.PackCode

/-! Generate the retained and discarded columns from two integers.
A third integer applies the finite menu independently to each
retained column. No information about the colouring is read. -/
namespace MSSC.Edition2.Rows.Deck
open Covering

variable (d : Deck)

def keep (z : Nat) := (front d.q (flag z)).take d.s

def drop (z : Nat) := (front d.q (flag z)).drop d.s

def input (x z i : Nat) := column d.q d.R (digit d.q x) ((d.keep z)[i]?.getD default)

def sample (v : Nat) : List Nat := d.menu[v]?.getD default

def row (x z y i : Nat) :=
  readOrder (d.sample (digit d.menu.length y i)) (d.input x z i)

def pieces (x z y i : Nat) := Pieces.cut d.core ((d.row x z y i).take (d.core.size d.H))

def group (x z y : Nat) := Pieces.collect ((List.range d.s).map (d.pieces x z y))

def unused (x z y : Nat) :=
  (List.range d.s).flatMap (fun i => (d.row x z y i).drop (d.core.size d.H)) ++
  ((d.drop z).flatMap (column d.q d.R (digit d.q x)) ++
  (List.range (d.n-d.R*d.q)).map (fun i => d.R*d.q+i))

theorem keep_length (z : Nat) : (d.keep z).length = d.s := by
  rw [keep,List.length_take,front_length,Nat.min_eq_left d.kept]

theorem input_len (x z i : Nat) : (d.input x z i).length = d.R := by
  rw [input,column,List.length_map,List.length_range]

theorem sample_valid {v : Nat} (lt : v < d.menu.length) :
    (List.range d.R).Perm (d.sample v) := by
  rw [← d.menu_size]
  exact table_perm _ _ (get_mem lt)

theorem row_perm (x z y i : Nat) : (d.input x z i).Perm (d.row x z y i) := by
  apply readOrder_perm
  rw [d.input_len]
  exact d.sample_valid (digit_lt d.menu_pos _ _)

theorem row_len (x z y i : Nat) : (d.row x z y i).length = d.R :=
  (d.row_perm x z y i).length_eq.symm.trans (d.input_len x z i)

theorem columns_hit (f : Nat → Tint)
    (hit : ((List.range d.n).map f).Perm (d.t.all d.H)) :
    ∃ x < d.q^d.R, ∃ z < 2^d.q,
      ∀ i < d.s, Below (d.core.all d.H) ((d.input x z i).map f) := by
  obtain ⟨p,cut,hp,ok⟩ := d.good_positions f hit
  obtain ⟨x,b,hx⟩ := digits (b:=d.q) (m:=d.R) (fun j v => v=p j)
    (fun j hj => ⟨_,hp j hj,rfl⟩)
  obtain ⟨z,bz,hz⟩ := flag_encode d.q cut
  refine ⟨x,b,z,bz,?_⟩
  intro i hi
  have mem : (d.keep z)[i]?.getD default ∈ d.keep z :=
    get_mem (by rw [keep_length]; exact hi)
  rw [input,column_eq hx]
  apply ok
  rw [← hz]
  exact mem

theorem group_hit (f : Nat → Tint)
    (hit : ((List.range d.n).map f).Perm (d.t.all d.H)) :
    ∃ x < d.q^d.R, ∃ z < 2^d.q, ∃ y < d.menu.length^d.s,
      (d.group x z y).Good d.used d.H f := by
  obtain ⟨x,b,z,bz,le⟩ := d.columns_hit f hit
  let P := fun i v => Arranged (d.core.shape d.H)
    ((readOrder (d.sample v) (d.input x z i)).take (d.core.size d.H) |>.map f)
  have choices : ∀ i < d.s, ∃ v < d.menu.length, P i v := by
    intro i hi
    have len : ((d.input x z i).map f).length = (d.core.shape d.H).flatten.length + d.D0 := by
      rw [d.menu_size,List.length_map,d.input_len]
    obtain ⟨p,hp,ok⟩ := table_complete _ _ (le i hi) len
    obtain ⟨v,lt,hv⟩ := List.mem_iff_getElem.mp (show p ∈ d.menu from hp)
    refine ⟨v,lt,?_⟩
    have legal : (List.range (d.input x z i).length).Perm (d.sample v) := by
      rw [d.input_len]; exact d.sample_valid lt
    unfold P
    rw [List.map_take,readOrder_map legal,sample,List.getElem?_eq_getElem lt,Option.getD_some,hv]
    exact ok
  obtain ⟨y,by',selected⟩ := digits P choices
  refine ⟨x,b,z,bz,y,by',?_⟩
  have good : ∀ u ∈ (List.range d.s).map (d.pieces x z y), u.Good d.core d.H f := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact Pieces.good_cut (selected i (List.mem_range.mp hi))
  have k := Pieces.collect_good good
  rw [List.length_map,List.length_range] at k
  exact k

end MSSC.Edition2.Rows.Deck
