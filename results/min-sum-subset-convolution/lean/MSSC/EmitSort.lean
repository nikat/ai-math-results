import MSSC.OrderCore
import MSSC.EmitRun
import MSSC.EmitJoin

/-! Build a sorted stream of modular keys ready for a linear traversal.
Only the key and payload bounds enter the required arithmetic width. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {xs : List Triple} {Q k z : Nat}

def sortedRows (pos : 0 < Q) (xs : List Triple) (d : Nat) := arrange (xs.map (convert pos)) d

def produce := Cmd.seq prepare sort

theorem produce_eval (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    ∃ t l, l ≤ (w+k)*(40*xs.length+16)+18*xs.length+15 ∧ Eval H W produce m t l ∧
      Ready t (2^(w+k)) (SliceK.front b c (w+k)) (SliceK.front c b (w+k)) xs.length ∧
      Tape t (SliceK.front b c (w+k)) (sortedRows pos xs (w+k)) ∧
      Intact b c xs.length m t := by
  obtain ⟨s,ev,src,dst,size,digits,tape,save⟩ :=
    prepare_eval pos h room read small fits bits
  have fit : Fit (w+k) (xs.map (convert pos)) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact ⟨Nat.le_of_lt (code_lt pos _ (small x hx).1 fits),
      Nat.le_trans (small x hx).2.2 (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨t,l,time,run,ready,out,frame⟩ := sort_eval (xs:=xs.map (convert pos))
    (by rw [List.length_map]; exact room.buffers) src dst
    (by rwa [List.length_map]) digits tape (Nat.le_refl _) fit bits
  rw [List.length_map] at time frame ready
  refine ⟨_,_,by omega,ev.seq run,ready,out,?_⟩
  intro j hj left right
  have h : safe j := by unfold safe; unfold kept at hj; omega
  exact (frame j h left right).trans (save j hj left)

theorem sortedRows_spec (pos : 0 < Q) (small : Small w xs) (fits : Q ≤ 2^k)
    (signed : (xs.map (convert pos)).Pairwise tagsFirst) :
    (sortedRows pos xs (w+k)).Pairwise emitOrder ∧
      Fit (w+k) (sortedRows pos xs (w+k)) ∧
      (sortedRows pos xs (w+k)).length = xs.length ∧
      pairCount (sortedRows pos xs (w+k)) = residualCount Q xs := by
  have keys : ∀ e ∈ xs.map (convert pos), e.1 < 2^(w+k) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact code_lt pos _ (small x hx).1 fits
  have perm := arrange_perm (xs.map (convert pos)) (w+k)
  refine ⟨(arrange_sorted keys).and (tags_arrange signed _),?_,
    perm.length_eq.trans (List.length_map _),(pairCount_perm perm).trans (pairCount_convert pos _)⟩
  intro e he
  have mem := perm.mem_iff.mp he
  refine ⟨Nat.le_of_lt (keys e mem),?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_trans (small x hx).2.2 (Nat.pow_le_pow_right (by decide) (by omega))

end MSSC.RAM.Flow.OrderK
