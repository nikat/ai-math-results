import MSSC.GatherRun

/-! Compose the table lookups and the output-sensitive RAM program.
In the total budget, each record in the full lists is charged at
most once, even when the keys are processed separately. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

variable {D : Covering.MapSpec n} {u : Mask.Addr D.bits} {ts js : List (Index n)}

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (command.emit pc)) (init : At H W pc m state)
    (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : n+B+2+k+4 ≤ W)
    (h : Tables m H W x y z g X Y Z)
    (src : Input m a b c (leftGroup D u ts g.val) (rightGroup D u js g.val))
    (room : Layout H W a b c (leftGroup D u ts g.val).length (rightGroup D u js g.val).length)
    (off : Separate x y z (2^n) b (groupSize D u ts js g.val))
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (last : Addr H W (b+OrderK.region g)) :
    ∃ t l, let result := RAM.run prog state l
           At H W (pc+command.size) t result ∧
           OrderK.PairsTape t (b+12*groupSize D u ts js g.val)
             (OrderK.taggedOutput D u pos X Y Z ts js (n+B+2+k) g.val) ∧
           t 34 = ↑(b+12*groupSize D u ts js g.val+2*groupCount D u Q X Y Z ts js g.val : Nat) ∧
           OrderK.Raw t b (groupRaw D u X Y Z ts js g.val) ∧ Preserves b (OrderK.region g) m t ∧
           l ≤ workload (n+B+2+k) (leftGroup D u ts g.val).length
             (rightGroup D u js g.val).length (groupCount D u Q X Y Z ts js g.val) ∧
           result.elapsed ≤ state.elapsed+l*W^2 ∧ space result ≤ H*W := by
  obtain ⟨t,l,cost,ev,out,tape,raw,save⟩ := command_eval pos ht hj hx hy hz fits bits
    h src room off digits modulus last
  obtain ⟨done,time,mem⟩ := ev.cost code init
  exact ⟨t,l,done,tape,out,raw,save,cost,time,mem⟩

variable (D : Covering.MapSpec n) (u : Mask.Addr D.bits) (Q : Nat)
  (X Y Z : Table n) (ts js : List (Index n)) (d : Nat) {ks : List Nat}

def groupCost (g : Nat) := workload d (leftGroup D u ts g).length
  (rightGroup D u js g).length (groupCount D u Q X Y Z ts js g)

theorem sum_cost (ks : List Nat) :
    (ks.map (groupCost D u Q X Y Z ts js d)).sum ≤
    (ks.map (groupWork D u Q X Y Z ts js d 36 9)).sum +
      19*(ks.map (groupSize D u ts js)).sum := by
  induction ks with
  | nil => simp
  | cons head ks ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add 19]
    dsimp only [groupCost,workload,OrderK.workSteps,groupWork,groupSize] at ih ⊢
    omega

theorem batch_cost (nd : ks.Nodup) (cover : Covers D u ts js ks) :
    (ks.map (groupCost D u Q X Y Z ts js d)).sum ≤
      (d*40+60)*recordCount D u ts js + (d*16+36)*ks.length + 9*fullHits D u Q X Y Z ts js := by
  have hits := batch_work D u Q X Y Z ts js d 36 nd cover
  have num := groupSize_sum_le D u ts js nd
  apply Nat.le_trans (sum_cost D u Q X Y Z ts js d ks)
  rw [Nat.add_mul] at hits ⊢
  omega

end MSSC.RAM.Flow.GatherK
