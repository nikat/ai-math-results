import MSSC.TierWeights
import MSSC.TierPlaced

/-! A split in the cover is the intersection of one target layer
and one right layer with the legal cuts. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

variable (r : Roles)

theorem arranged_cons :
    Arranged (q::B) w ↔ (w.take q.length).Perm q ∧ Arranged B (w.drop q.length) := by
  constructor
  · rintro ⟨u,v,rfl,head,tail⟩
    rw [←head.length_eq,List.take_left,List.drop_left]
    exact ⟨head,tail⟩
  · rintro ⟨head,tail⟩
    exact ⟨_,_,(List.take_append_drop ..).symm,head,tail⟩

theorem arranged_layer (c : Cut n) (len : is.length = B.flatten.length) :
    Arranged B (is.map (encode c)) ↔
    Layer (parts (target r) is B) (recipient r c).1 ∧
    Layer (parts (second r) is B) (recipient r c).2 := by
  induction B generalizing is with
  | nil =>
    have : is = [] := by simpa using len
    simp [this,Arranged,Layer,parts]
  | cons q B ih =>
    rw [List.flatten_cons,List.length_append] at len
    have l : ((is.take q.length).map (encode c)).length = q.length := by
      rw [List.length_map,List.length_take]; omega
    have h : (is.drop q.length).length = B.flatten.length := by
      rw [List.length_drop]; omega
    rw [arranged_cons,←List.map_take,←List.map_drop,perm_iff r l,target_count,second_count,ih h,
      parts,parts,layer_cons,layer_cons]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩, fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩⟩

def slices (f : List Tint → Nat) (n : Nat) (B : Shape) (p : List Nat) :=
  parts f (positions n p) B

theorem pos_length (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (positions n p).length = B.flatten.length :=
  (positions_perm hp).length_eq.trans (by simp [len])

theorem mem_layer (hp : (List.range n).Perm p) (len : B.flatten.length = n) (hc : Legal c) :
    c ∈ splitCuts n B p ↔
      Layer (slices (target r) n B p) (recipient r c).1 ∧
      Layer (slices (second r) n B p) (recipient r c).2 := by
  rw [mem_splitCuts hp len,and_iff_right hc,read_positions hp]
  exact arranged_layer r c (pos_length hp len)

end MSSC.Covering.Tier
