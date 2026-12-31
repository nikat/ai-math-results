import MSSC.Parts
import MSSC.RepeatedBound

/-! Compose independent order families and bound the cost of ordering
repeated blocks. Orders are lists of positions, from first to last. -/
namespace MSSC.Covering

theorem classCount_le_three (q : List Tint) : classCount q ≤ 3^q.length := by
  have h := typeWeight_upper [0,1,2] q
  have e : typeWeight [0,1,2] q = 1 := by
    unfold typeWeight
    rw [show ([0,1,2]:List Tint).count 0 = 1 from rfl,
      show ([0,1,2]:List Tint).count 1 = 1 from rfl,
      show ([0,1,2]:List Tint).count 2 = 1 from rfl]
    simp
  rw [e, Nat.mul_one] at h
  exact h

theorem classCount_log (q : List Tint) : (classCount q).log2 ≤ 2*q.length := by
  have pos := classCount_pos q
  have h : classCount q ≤ 2^(2*q.length) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans (classCount_le_three q) (Nat.pow_le_pow_left (by decide) _)
  have h' := Nat.lt_of_le_of_lt h
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  exact Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt pos)).mpr h')

/-- The per-block loss for ordering the mixed region uses two independent
histogram counts. The additive one in the logarithmic factor includes the
empty region. -/
theorem coarse_cap (B : Shape) (b : Nat) :
    orderCap (coarse B b) ≤
      ((B.flatten.length+1)^2)^b * (2*(b*B.flatten.length)+1) := by
  let C := coarse B b
  have cap : classCount C.flatten ≤ ((B.flatten.length+1)^2)^b * partCount C := by
    rw [show partCount C = _ from coarse_count B b, ← Nat.mul_pow]
    exact classCount_repeat B.flatten b
  have first := (Nat.div_le_iff_le_mul (partCount_pos C)).mpr
    (show classCount C.flatten + partCount C - 1 ≤
      ((B.flatten.length+1)^2)^b * partCount C + partCount C - 1 by omega)
  have h := classCount_log (coarse B b).flatten
  rw [coarse_length] at h
  exact Nat.mul_le_mul first (Nat.add_le_add_right h 1)

theorem mixedOrders_finite (B : Shape) (b : Nat) :
    (mixedOrders B b).length ≤
      ((B.flatten.length+1)^2 * (splitCover B).length)^b *
        (2*(b*B.flatten.length)+1) := by
  rw [mixedOrders_length, Nat.mul_pow]
  have cap := Nat.le_trans (splitCover_spec (coarse B b)).2.2 (coarse_cap B b)
  exact Nat.le_trans (Nat.mul_le_mul_right _ cap) (Nat.le_of_eq (by ac_rfl))

structure Family (B : Shape) where
  orders : List (List Nat)
  valid : ∀ p ∈ orders, (slots B).Perm p
  covers : ∀ w : List Tint, w.Perm B.flatten →
    ∃ p ∈ orders, Arranged B (readOrder p w)

def splitFamily (B : Shape) : Family B :=
  ⟨splitCover B,(splitCover_spec B).2.1,(splitCover_spec B).1⟩

def mixedFamily (B : Shape) (b : Nat) : Family (fine B b) :=
  ⟨mixedOrders B b,(mixedOrders_spec B b).2,(mixedOrders_spec B b).1⟩

def refineOrder (keep : Nat) (p d : List Nat) : List Nat :=
  p.take keep ++ readOrder d (p.drop keep)

variable {U V : List Tint} {B : Shape}

private theorem target_len (p : List Nat)
    (hp : (slots [U,V,B.flatten]).Perm p) :
    (p.drop (U.length+V.length)).length = B.flatten.length := by
  have h := hp.length_eq
  simp only [slots,List.length_range,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.length_append] at h
  rw [List.length_drop]; omega

theorem refineOrder_perm {p d : List Nat} (hp : (slots [U,V,B.flatten]).Perm p)
    (hd : (slots B).Perm d) :
    (slots (U::V::B)).Perm (refineOrder (U.length+V.length) p d) := by
  have len := target_len (B := B) p hp
  have parts : slots (U::V::B) = slots [U,V,B.flatten] := by
    simp only [slots,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [parts]
  have per : (p.drop (U.length+V.length)).Perm (readOrder d (p.drop (U.length+V.length))) :=
    readOrder_perm (by rw [len]; exact hd)
  have eq := per.append_left (p.take (U.length+V.length))
  rw [List.take_append_drop] at eq
  exact hp.trans eq

def refineWord (keep : Nat) (d : List Nat) (w : List Tint) :=
  w.take keep ++ readOrder d (w.drop keep)

theorem refineOrder_read {p d : List Nat} (hp : (slots [U,V,B.flatten]).Perm p)
    (hd : (slots B).Perm d) (w : List Tint) :
    readOrder (refineOrder (U.length+V.length) p d) w =
      refineWord (U.length+V.length) d (readOrder p w) := by
  have good : (List.range (p.drop (U.length+V.length)).length).Perm d := by
    rw [target_len (B := B) p hp]
    exact hd
  let get := fun i : Nat => w[i]?.getD default
  change ((p.take (U.length+V.length) ++ readOrder d (p.drop (U.length+V.length))).map get) = _
  rw [List.map_append,readOrder_map good, List.map_take, List.map_drop]
  rfl

/-- Split just the last part, leaving the first two ordered classes intact. -/
def Family.refineLast (outer : Family [U,V,B.flatten]) (inner : Family B) :
    Family (U::V::B) where
  orders := outer.orders.flatMap fun p =>
    inner.orders.map (refineOrder (U.length+V.length) p)
  valid := by
    intro z hz
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    exact refineOrder_perm (outer.valid p hp) (inner.valid d hd)
  covers := by
    intro w hw
    have h : w.Perm [U,V,B.flatten].flatten := by
      simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using hw
    obtain ⟨p,hp,u,us,hp1,hu,v,vs,hp2,hv,x,xs,hp3,hx,hxs⟩ := outer.covers w h
    change xs = [] at hxs
    rw [hxs,List.append_nil] at hp3
    obtain ⟨d,hd,good⟩ := inner.covers x hx
    refine ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨d,hd,rfl⟩⟩,?_⟩
    rw [refineOrder_read (outer.valid p hp) (inner.valid d hd),hp1,hp2,hp3,
      ← List.append_assoc,refineWord,←hu.length_eq,←hv.length_eq,
      ← List.length_append, List.take_left, List.drop_left, List.append_assoc]
    exact ⟨_,_,rfl,hu,_,_,rfl,hv,good⟩

theorem Family.refineLast_length (outer : Family [U,V,B.flatten]) (inner : Family B) :
    (outer.refineLast inner).orders.length = outer.orders.length * inner.orders.length :=
  map_product_length _ _ _

end MSSC.Covering
