import MSSC.PackColours

/-! A four-counter family of legal orders. Every colouring is covered,
and a wrong guess of the unused colours still gives a permutation. -/
namespace MSSC.Edition2.Rows.Deck
open Covering

variable (d : Deck)

def remainder (x z y w : Nat) :=
  assign ((List.range d.E).map (ternary w)) (d.extra.all d.H) (d.unused x z y)

def order (x z y w : Nat) :=
  ((d.group x z y).join (Pieces.cut d.extra (d.remainder x z y w))).order

def count := d.q^d.R * 2^d.q * d.menu.length^d.s * 3^d.E

theorem valid (x z y w : Nat) : (List.range d.n).Perm (d.order x z y w) := by
  have a : (d.unused x z y).Perm (d.remainder x z y w) :=
    assign_perm (by rw [List.length_map,List.length_range,d.unused_length])
      ((d.unused_length x z y).trans d.extra_size.symm)
  unfold order
  apply List.Perm.trans _ (Pieces.join_order ..).symm
  rw [Pieces.cut_order]
  exact (d.group_perm x z y).symm.trans (a.append_left _)

theorem covers (f : Nat → Tint) (hit : ((List.range d.n).map f).Perm (d.t.all d.H)) :
    ∃ x < d.q^d.R, ∃ z < 2^d.q, ∃ y < d.menu.length^d.s, ∃ w < 3^d.E,
      Arranged (d.t.shape d.H) ((d.order x z y w).map f) := by
  obtain ⟨x,hx,z,hz,y,hy,ok⟩ := d.group_hit f hit
  have found := d.unused_hit x z y f hit ok
  obtain ⟨w,hw,guess⟩ := ternary_encode ((d.unused x z y).map f)
  rw [List.length_map,d.unused_length] at hw guess
  refine ⟨x,hx,z,hz,y,hy,w,hw,?_⟩
  have extra : (Pieces.cut d.extra (d.remainder x z y w)).Good d.extra d.H f := by
    apply Pieces.good_cut
    rw [remainder,guess,assign_correct found]
    exact arranged_self _
  exact ((ok.join extra).same d.used_le.complete).order

def orders :=
  (List.range (d.q^d.R)).flatMap fun x =>
  (List.range (2^d.q)).flatMap fun z =>
  (List.range (d.menu.length^d.s)).flatMap fun y =>
  (List.range (3^d.E)).map (d.order x z y)

theorem orders_length : d.orders.length = d.count := by
  simp only [orders,count,List.length_flatMap,List.length_map,List.length_range,
    ← sum_map,sum_const,Nat.mul_assoc]

theorem member {p : List Nat} :
    p ∈ d.orders ↔
      ∃ x < d.q^d.R, ∃ z < 2^d.q, ∃ y < d.menu.length^d.s, ∃ w < 3^d.E,
        d.order x z y w = p := by
  simp only [orders,List.mem_flatMap,List.mem_map,List.mem_range]

def family : Family (d.t.shape d.H) where
  orders := d.orders
  valid := by
    intro p hp
    obtain ⟨x,_,z,_,y,_,w,_,rfl⟩ := d.member.mp hp
    exact d.valid x z y w
  covers := by
    intro v hv
    let f := fun i : Nat => v[i]?.getD default
    have hit : ((List.range d.n).map f).Perm (d.t.all d.H) := by
      unfold f
      rw [range_get v (show v.length = d.n from hv.length_eq)]
      exact hv
    obtain ⟨x,hx,z,hz,y,hy,w,hw,ok⟩ := d.covers f hit
    exact ⟨_,d.member.mpr ⟨x,hx,z,hz,y,hy,w,hw,rfl⟩,ok⟩

theorem family_length : d.family.orders.length = d.count := d.orders_length

end MSSC.Edition2.Rows.Deck
