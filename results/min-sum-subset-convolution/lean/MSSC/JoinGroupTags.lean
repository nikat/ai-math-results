import MSSC.JoinGroups
import MSSC.JoinTags
import MSSC.EmitSort

/-! The two signed rows at a fixed structural key give both a count
and a list of matched recipient labels. Arbitrary sorting depths
preserve the report multiset, including repeated input labels. -/
namespace MSSC.Covering.Join
open Mask RAM.Flow.OrderK

variable {n B Q W : Nat} (m : MapSpec n) (a : Addr m.bits)
  (X Y Z : Table n) (ts js : List (Index n)) (g : Nat)

def groupRaw :=
  taggedRows m a X Y Z (leftGroup m a ts g) (rightGroup m a js g) leftTag rightTag

theorem groupRaw_size :
    (groupRaw m a X Y Z ts js g).length =
      (leftGroup m a ts g).length + (rightGroup m a js g).length := by
  rw [groupRaw,taggedRows,tagged,List.length_append,List.length_map,List.length_map]

theorem groupRaw_signed (pos : 0 < Q) :
    ((groupRaw m a X Y Z ts js g).map (convert pos)).Pairwise tagsFirst := by
  rw [groupRaw,taggedRows,tagged,List.map_append,List.map_map,List.map_map]
  apply tags_append
  · intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact leftTag_pos x
  · intro e he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
    exact rightTag_nonpos y

theorem groupRaw_count (Q : Nat) :
    residualCount Q (groupRaw m a X Y Z ts js g) = groupCount m a Q X Y Z ts js g :=
  tagged_count Q _ _ _ _ _ _ _ leftTag rightTag
    (fun x _ => leftTag_pos x) (fun y _ => rightTag_nonpos y)

theorem groupRaw_small (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) :
    Small (n+B+2) (groupRaw m a X Y Z ts js g) :=
  taggedRows_small m a X Y Z _ _ hx hy hz

theorem groupRaw_perm (pos : 0 < Q) (d : Nat) :
    (reports (sortedRows pos (groupRaw m a X Y Z ts js g) d)).Perm
      (groupReports m a pos X Y Z ts js leftTag rightTag g) :=
  reports_perm (arrange_perm _ _)

theorem groupRaw_member (pos : 0 < Q) (d : Nat) {e : RAM.Flow.OrderK.Report}
    (he : e ∈ reports (sortedRows pos (groupRaw m a X Y Z ts js g) d)) :
    ∃ x ∈ leftGroup m a ts g, ∃ y ∈ rightGroup m a js g,
      passes m a Q X Y Z x y = true ∧ recipientTag (x.2,y.1) = e := by
  have tags : (groupReports m a pos X Y Z ts js leftTag rightTag g).Perm
      ((pairs (leftGroup m a ts g) (rightGroup m a js g) (passes m a Q X Y Z)).map
        (signedTags leftTag rightTag)) :=
    reports_tagged pos _ _ _ _ _ _ _ leftTag rightTag
      (fun x _ => leftTag_pos x) (fun y _ => rightTag_nonpos y)
  have perm := (groupRaw_perm m a X Y Z ts js g pos d).trans tags
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := List.mem_map.mp (perm.mem_iff.mp he)
  obtain ⟨hx,hy,pass⟩ := mem_pairs.mp hxy
  exact ⟨x,hx,y,hy,pass,eq⟩

theorem groupRaw_fit (pos : 0 < Q) (d : Nat) (bits : n+2 ≤ W) :
    ∀ e ∈ reports (sortedRows pos (groupRaw m a X Y Z ts js g) d),
      RAM.Flow.Data W e.1 ∧ RAM.Flow.Data W e.2 := by
  intro e he
  obtain ⟨x,_,y,_,_,rfl⟩ := groupRaw_member m a X Y Z ts js g pos d he
  have fit (v : Int) (h : v.natAbs ≤ 2^n) : RAM.Flow.Data W v :=
    Nat.le_trans (Kron.width_of_pow h) bits
  refine ⟨fit _ ?_,fit _ ?_⟩
  · change (leftTag x).natAbs ≤ _
    unfold leftTag
    have := x.2.isLt
    omega
  · change (rightTag y).natAbs ≤ _
    rw [rightTag,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.le_of_lt y.1.isLt

end MSSC.Covering.Join
