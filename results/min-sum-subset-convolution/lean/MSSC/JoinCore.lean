import MSSC.JoinRun

/-! The matched labels can be decoded independently of the order
of the keys and the order chosen for the two input streams. -/
namespace MSSC.RAM.Flow.OrderK
open Covering Covering.Join

variable {n B k H W Q a : Nat} {m : Mem}
  {ts js : List (Index n)} {X Y Z : Table n}
  {D : MapSpec n} {u : Mask.Addr D.bits} {g : Index n}

theorem linked_group {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (linear.emit pc)) (init : At H W pc m state)
    (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : n+B+2+k+4 ≤ W)
    (src : m 28 = a) (size : m 30 = groupSize D u ts js g.val)
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+region g))
    (read : Raw m a (groupRaw D u X Y Z ts js g.val)) :
    ∃ t l, let result := RAM.run prog state l
           At H W (pc+linear.size) t result ∧
           PairsTape t (a+12*groupSize D u ts js g.val)
             (taggedOutput D u pos X Y Z ts js (n+B+2+k) g.val) ∧
           t 34 = ↑(a+12*groupSize D u ts js g.val+2*groupCount D u Q X Y Z ts js g.val : Nat) ∧
           Raw t a (groupRaw D u X Y Z ts js g.val) ∧
           Limits a (groupSize D u ts js g.val) (groupCount D u Q X Y Z ts js g.val) m t ∧
           l ≤ groupWork D u Q X Y Z ts js (n+B+2+k) 26 9 g.val ∧
           result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  obtain ⟨t,l,cost,ev,out,tape,raw,save⟩ := group_eval pos ht hj hx hy hz fits bits src size
    digits modulus lo last read
  obtain ⟨done,time,mem⟩ := ev.cost code init
  exact ⟨t,l,done,tape,out,raw,save,cost,time,mem⟩

variable (D : MapSpec n) (u : Mask.Addr D.bits) (pos : 0 < Q) (X Y Z : Table n)
  {ks : List Nat}

theorem joined_output (ht : ts.Nodup) (hj : js.Nodup) (d : Nat)
    (nd : ks.Nodup) (cover : Covers D u ts js ks) :
    ((ks.flatMap (taggedOutput D u pos X Y Z ts js d)).map (decodeTag n)).Perm
      ((validLabels ts js).filter (retain D u Q X Y Z)) := by
  have p : (ks.flatMap (taggedOutput D u pos X Y Z ts js d)).Perm
      (ks.flatMap (groupReports D u pos X Y Z ts js leftTag rightTag)) := by
    clear cover nd
    induction ks with
    | nil => exact .refl _
    | cons k ks ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (groupRaw_perm D u X Y Z ts js k pos d).append ih
  have eq : (ks.flatMap (taggedOutput D u pos X Y Z ts js d)).Perm
      (((validLabels ts js).filter (retain D u Q X Y Z)).map recipientTag) :=
    p.trans (grouped_reports D u pos X Y Z ht hj leftTag rightTag (fun x _ => leftTag_pos x)
      (fun y _ => rightTag_nonpos y) ks nd cover)
  simpa [List.map_map,Function.comp_def] using eq.map (decodeTag n)

theorem joined_budget (ts js : List (Index n)) (d : Nat) (nd : ks.Nodup)
    (cover : Covers D u ts js ks) :
    (ks.map (groupWork D u Q X Y Z ts js d 26 9)).sum ≤
      (d*40+41)*recordCount D u ts js + (d*16+26)*ks.length + 9*fullHits D u Q X Y Z ts js :=
  batch_work D u Q X Y Z ts js d 26 nd cover

end MSSC.RAM.Flow.OrderK
