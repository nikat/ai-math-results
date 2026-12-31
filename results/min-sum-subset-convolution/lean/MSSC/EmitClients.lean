import MSSC.EmitDeliver
import MSSC.EmitBump

/-! Two concrete clients. One writes out matching pairs. The other
accumulates directly into a bounded array of counters. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {xs : List Triple} {Q k z : Nat}

variable {d M P L : Nat}

theorem written_eval (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) (signed : (xs.map (convert pos)).Pairwise tagsFirst)
    (ptr : m 33 = z)
    (stack : Space H W b c z xs.length (writeWork d (reports (sortedRows pos xs (w+k)))))
    (dst : m 34 = d) (lo : 80 ≤ d) (last : Addr H W (d+2*residualCount Q xs))
    (sep : d+2*residualCount Q xs ≤ z ∨ z+xs.length ≤ d)
    (fit : ∀ e ∈ reports (sortedRows pos xs (w+k)), Data W e.1 ∧ Data W e.2) :
    ∃ t l, l ≤ listCost (w+k) xs.length (residualCount Q xs) 4 ∧
      Eval H W (deliver writePair) m t l ∧ t 34 = ↑(d+2*residualCount Q xs : Nat) ∧
      PairsTape t d (reports (sortedRows pos xs (w+k))) ∧
      Leaves b c z xs.length (writeWork d (reports (sortedRows pos xs (w+k)))) m t := by
  have eq := (reports_length (sortedRows pos xs (w+k))).trans
    (sortedRows_spec pos small fits signed).2.2.2
  have lo₁ := room.buffers.src
  have lo₂ := room.buffers.dst
  have v := write_visitor (N:=xs.length) lo stack.stack
    (by rw [eq]; exact last) (by rwa [eq]) fit
  obtain ⟨t,l,time,ev,⟨out,tape,_⟩,keep⟩ := deliver_eval pos h room read small fits bits signed ptr
    stack v (fun _ fr => written_start ((fr 34 (by unfold kept; decide) (by omega) (by omega)).trans dst))
  rw [eq] at out
  exact ⟨_,_,time,ev,out,tape,keep⟩

theorem bumped_eval (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) (signed : (xs.map (convert pos)).Pairwise tagsFirst)
    (ptr : m 33 = z)
    (stack : Space H W b c z xs.length (bumpWork d M))
    (dst : m 35 = d) (stride : m 36 = P) (pp : 0 < P) (lo : 80 ≤ d)
    (last : Addr H W (d+M)) (sep : d+M ≤ z ∨ z+xs.length ≤ d)
    (fit : ∀ e ∈ reports (xs.map (convert pos)), 0 < e.1 ∧ e.2 ≤ 0 ∧ bumpOffset P e < M)
    (cap : ∀ j, j < M → (m (d+j)).natAbs + residualCount Q xs ≤ 2^L)
    (width : L+2 ≤ W) :
    ∃ t l, l ≤ listCost (w+k) xs.length (residualCount Q xs) 7 ∧
      Eval H W (deliver bump) m t l ∧
      (∀ j, j < M → t (d+j) = m (d+j) + ↑(bumpCount P (reports (xs.map (convert pos))) j)) ∧
      Leaves b c z xs.length (bumpWork d M) m t := by
  have eq := (reports_length (sortedRows pos xs (w+k))).trans
    (sortedRows_spec pos small fits signed).2.2.2
  have perm := reports_perm (arrange_perm (xs.map (convert pos)) (w+k))
  have v := bump_visitor (initial:=m) (expected:=reports (sortedRows pos xs (w+k)))
    pp lo stack.stack last sep (fun e he => fit e (perm.mem_iff.mp he))
    (fun j hj => by rw [eq]; exact cap j hj) width
  have lo₁ := room.buffers.src
  have lo₂ := room.buffers.dst
  have initial (u : Mem) (fr : Intact b c xs.length m u) :
      Bumped m d M P (reports (sortedRows pos xs (w+k))) u [] := by
    refine ⟨(fr 35 (by unfold kept; decide) (by omega) (by omega)).trans dst,
      (fr 36 (by unfold kept; decide) (by omega) (by omega)).trans stride,List.nil_prefix,?_⟩
    intro j hj
    have off := stack.sep
    have safe : ¬(b ≤ d+j ∧ d+j < b+2*xs.length ∨ c ≤ d+j ∧ d+j < c+2*xs.length) :=
      fun e => (off _ e).2 (.inr ⟨by omega,by omega⟩)
    simp only [bumpCount,List.countP_nil,Int.natCast_zero,Int.add_zero]
    exact fr _ (by unfold kept; omega) (by omega) (by omega)
  obtain ⟨t,l,time,ev,out,keep⟩ := deliver_eval pos h room read small fits bits signed ptr stack v initial
  exact ⟨_,_,time,ev,out.finish perm,keep⟩

end MSSC.RAM.Flow.OrderK
