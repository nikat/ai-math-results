import MSSC.OrderCount
import MSSC.CyclicResidue

/-! Encode a structural key and a signed residue as one nonnegative
key. The signed payload identifies which side produced the record. -/
namespace MSSC.RAM.Flow.OrderK

abbrev Triple := Nat × Int × Int

variable {Q : Nat}

def convert (pos : 0 < Q) (e : Triple) : Entry :=
  (e.1*Q+(Cyclic.key pos e.2.1).val,e.2.2)

theorem convert_lt (pos : 0 < Q) {e : Triple} {N : Nat} (lt : e.1 < N) :
    (convert pos e).1 < N*Q := by
  have le := Nat.mul_le_mul_right Q lt
  rw [Nat.succ_mul] at le
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Cyclic.key pos e.2.1).isLt _) le

theorem convert_eq (pos : 0 < Q) (e f : Triple) :
    (convert pos f).1 = (convert pos e).1 ↔
      e.1 = f.1 ∧ ExactFilter.hit Q (f.2.1-e.2.1) = true := by
  have residue : (Cyclic.key pos f.2.1).val = (Cyclic.key pos e.2.1).val ↔
      ExactFilter.hit Q (f.2.1-e.2.1) = true := by
    rw [←Int.natCast_inj,Cyclic.key_cast,Cyclic.key_cast]
    simpa using (ExactFilter.hit_iff Q f.2.1 0 e.2.1).symm
  rw [←residue]
  simp only [convert]
  constructor
  · intro h
    rw [Nat.mul_comm f.1,Nat.mul_comm e.1] at h
    have same := congrArg (fun i => i % Q) h
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (Cyclic.key pos f.2.1).isLt,
      Nat.mod_eq_of_lt (Cyclic.key pos e.2.1).isLt] at same
    rw [same] at h
    exact ⟨(Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel h)).symm,same⟩
  · rintro ⟨eq,same⟩
    rw [eq,same]

def residualCount (Q : Nat) (xs : List Triple) : Nat :=
  (xs.map fun e => if 0 < e.2.2 then
    xs.countP (fun f => decide (f.2.2 ≤ 0 ∧ e.1 = f.1 ∧
      ExactFilter.hit Q (f.2.1-e.2.1) = true)) else 0).sum

theorem pairCount_convert (pos : 0 < Q) (xs : List Triple) :
    pairCount (xs.map (convert pos)) = residualCount Q xs := by
  rw [pairCount,List.map_map,residualCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  dsimp only [Function.comp_apply]
  have h : (convert pos e).2 = e.2.2 := rfl
  rw [h]
  split
  · rw [rights,List.countP_map]
    apply List.countP_congr
    intro f _
    simp only [Function.comp_apply,decide_eq_true_eq,convert_eq]
    exact and_comm
  · rfl

variable {X Y : Type}

def tagged (xs : List X) (ys : List Y) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) (l : X → Int) (r : Y → Int) : List Triple :=
  xs.map (fun i => (a i,z i-x i,l i)) ++ ys.map (fun j => (b j,y j,r j))

def hitCount (Q : Nat) (xs : List X) (ys : List Y) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) : Nat :=
  (xs.map fun i => ys.countP (fun j => decide (a i = b j ∧
    ExactFilter.hit Q (x i+y j-z i) = true))).sum

theorem tagged_count (Q : Nat) (xs : List X) (ys : List Y) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) (l : X → Int) (r : Y → Int)
    (left : ∀ i ∈ xs, 0 < l i) (right : ∀ j ∈ ys, r j ≤ 0) :
    residualCount Q (tagged xs ys a b x z y l r) = hitCount Q xs ys a b x z y := by
  rw [residualCount,tagged,List.map_append,List.sum_append,List.map_map,List.map_map,hitCount]
  have zero (f : Y → Nat) (h : ∀ j ∈ ys, f j = 0) : (ys.map f).sum = 0 := by
    rw [List.map_eq_replicate_iff.mpr h,List.sum_replicate_nat,Nat.mul_zero]
  refine Eq.trans (congr (congrArg Nat.add ?_) ?_) (Nat.add_zero _)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,ite_eq_left (left _ hi),List.countP_append,List.countP_map]
    refine Eq.trans (congr (congrArg Nat.add ?_) ?_) (Nat.zero_add _)
    · apply List.countP_eq_zero.mpr
      intro v hv
      simp [Int.not_le.mpr (left v hv)]
    apply List.countP_congr
    intro j hj
    simp only [Function.comp_apply,decide_eq_true_eq,right _ hj,true_and]
    rw [show y j - (z i-x i) = x i+y j-z i by omega]
  · apply zero
    intro j hj
    simp only [Function.comp_apply,ite_eq_right (Int.not_lt.mpr (right _ hj))]

theorem pairCount_tagged (pos : 0 < Q) (xs : List X) (ys : List Y) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) (l : X → Int) (r : Y → Int)
    (left : ∀ i ∈ xs, 0 < l i) (right : ∀ j ∈ ys, r j ≤ 0) :
    pairCount ((tagged xs ys a b x z y l r).map (convert pos)) =
      hitCount Q xs ys a b x z y :=
  (pairCount_convert pos _).trans (tagged_count Q xs ys a b x z y l r left right)

end MSSC.RAM.Flow.OrderK
