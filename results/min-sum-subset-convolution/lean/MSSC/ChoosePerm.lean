import MSSC.GatherCore

/-! Label unranking may enumerate either side of a structural group
in a different order. Only the order of reports can change. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z : Nat} {m : Mem}
  {X Y Z : Table n} {g : Index n} {xs ys : List (Label n)}
  {D : Covering.MapSpec n} {u : Mask.Addr D.bits} {ts js : List (Index n)}

theorem outputRows_perm (X Y Z : Table n)
    (px : xs.Perm (leftGroup D u ts g.val)) (py : ys.Perm (rightGroup D u js g.val)) :
    (outputRows g X Y Z xs ys).Perm (groupRaw D u X Y Z ts js g.val) := by
  rw [← group_rows]
  exact (px.map _).append (py.map _)

theorem outputRows_signed (pos : 0 < Q) (g : Index n) (X Y Z : Table n)
    (xs ys : List (Label n)) :
    ((outputRows g X Y Z xs ys).map (OrderK.convert pos)).Pairwise OrderK.tagsFirst := by
  rw [outputRows,List.map_append,List.map_map,List.map_map]
  apply OrderK.tags_append
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact leftTag_pos i
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact rightTag_nonpos i

theorem outputRows_reports (pos : 0 < Q) (X Y Z : Table n) (d : Nat)
    (px : xs.Perm (leftGroup D u ts g.val)) (py : ys.Perm (rightGroup D u js g.val)) :
    (OrderK.reports (OrderK.sortedRows pos (outputRows g X Y Z xs ys) d)).Perm
      (OrderK.taggedOutput D u pos X Y Z ts js d g.val) := by
  have perm := (outputRows_perm X Y Z px py).map (OrderK.convert pos)
  exact OrderK.reports_perm ((OrderK.arrange_perm _ _).trans
    (perm.trans (OrderK.arrange_perm _ _).symm))

theorem command_perm_eval (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (px : xs.Perm (leftGroup D u ts g.val)) (py : ys.Perm (rightGroup D u js g.val))
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : n+B+2+k+4 ≤ W)
    (h : Tables m H W x y z g X Y Z)
    (src : Input m a b c xs ys) (room : Layout H W a b c xs.length ys.length)
    (off : Separate x y z (2^n) b (groupSize D u ts js g.val))
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (last : Addr H W (b+OrderK.region g)) :
    ∃ t l ds, l ≤ workload (n+B+2+k) (leftGroup D u ts g.val).length
        (rightGroup D u js g.val).length (groupCount D u Q X Y Z ts js g.val) ∧
      Eval H W command m t l ∧
      t 34 = ↑(b+12*groupSize D u ts js g.val+2*groupCount D u Q X Y Z ts js g.val : Nat) ∧
      OrderK.PairsTape t (b+12*groupSize D u ts js g.val) ds ∧
      ds.Perm (OrderK.taggedOutput D u pos X Y Z ts js (n+B+2+k) g.val) ∧
      OrderK.Raw t b (outputRows g X Y Z xs ys) ∧ Preserves b (OrderK.region g) m t := by
  have size : xs.length+ys.length = groupSize D u ts js g.val :=
    by rw [px.length_eq,py.length_eq]; rfl
  obtain ⟨s,ev,len,read,keep⟩ := gather_eval h src room (size.symm ▸ off) hx hy hz (by omega)
  rw [size] at len keep
  have mid := room.mid
  have perm := outputRows_perm X Y Z px py
  have num : (outputRows g X Y Z xs ys).length = groupSize D u ts js g.val :=
    perm.length_eq.trans (groupRaw_size D u X Y Z ts js g.val)
  have cnt : OrderK.residualCount Q (outputRows g X Y Z xs ys) =
      groupCount D u Q X Y Z ts js g.val := by
    rw [← groupRaw_count,← OrderK.pairCount_convert pos,← OrderK.pairCount_convert pos]
    exact OrderK.pairCount_perm (perm.map _)
  have cap := OrderK.region_bound D u Q X Y Z ht hj g
  have reports := outputRows_reports pos X Y Z (n+B+2+k) px py
  have small : OrderK.Small (n+B+2) (outputRows g X Y Z xs ys) :=
    fun e he => groupRaw_small D u X Y Z ts js g.val hx hy hz e (perm.mem_iff.mp he)
  obtain ⟨t,l,time,run,out,tape,raw,save⟩ := OrderK.linear_eval pos
    ((keep 28 (by decide) (by omega)).trans src.base)
    (by rw [num]; exact len)
    ((keep 32 (by decide) (by omega)).trans digits)
    ((keep 46 (by decide) (by omega)).trans modulus) mid
    (last.down (by rw [num,cnt]; omega)) read small fits bits
    (outputRows_signed pos g X Y Z xs ys)
    (fun e he => groupRaw_fit D u X Y Z ts js g.val pos _ (by omega) e (reports.mem_iff.mp he))
  rw [num,cnt] at time out save
  rw [num] at tape
  refine ⟨_,_,_,?_,ev.seq run,out,tape,reports,raw,?_⟩
  · rw [px.length_eq,py.length_eq]
    unfold workload
    unfold groupSize at time
    omega
  · intro j hj away
    exact (save j hj.2 (by omega)).trans (keep j hj.1 (by omega))

end MSSC.RAM.Flow.GatherK
