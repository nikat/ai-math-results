import MSSC.OrderLoop
import MSSC.OrderFold
import MSSC.FlowCosts
import MSSC.SliceBanks

/-! Count all equal-key pairs with opposite tags. Both the running
time and the touched interval are independent of the number of pairs. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

def count := Cmd.seq start sweep

theorem count_eval (sorted : xs.Pairwise (fun e f => e.1 ≤ f.1))
    (zero : m 2 = 0) (one : m 3 = 1) (src : m 20 = a)
    (size : m 22 = xs.length) (tape : Tape m a xs) (lo : 80 ≤ a)
    (last : Addr H W (a+2*xs.length)) (fit : Fit w xs)
    (num : xs.length ≤ 2^w) (square : xs.length*xs.length ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ 22*xs.length+5 ∧ Eval H W count m t l ∧ t 27 = ↑(pairCount xs) ∧
      (∀ j, j < 13 ∨ 27 < j → t j = m j) := by
  obtain ⟨s,ev,k,l,r,c,save⟩ := start_eval (m:=m) (last.down (j:=27) (by omega))
  have state : Registers s startTally := ⟨k,l,r,c⟩
  obtain ⟨t,d,time,run,done,hold⟩ := sweep_eval counted_start (fun _ _ => Nat.zero_le _) sorted
    state ((save _ (by decide)).trans zero) ((save _ (by decide)).trans one)
    ((save _ (by decide)).trans src) ((save _ (by decide)).trans size)
    (tape_congr tape (fun j hj _ => save j (by omega)))
    lo last fit (by simp) num square bits
  refine ⟨_,_,by omega,ev.seq run,?_,fun j hj => (hold j hj).trans (save j (by omega))⟩
  rw [done.2.2.2,(counted_sorted sorted).total]

def matchCount := Cmd.seq sort count

def charge (k N : Nat) := k*(40*N+16)+22*N+10

def kept (j : Nat) := j < 2 ∨ 6 < j ∧ j < 10 ∨ 27 < j

theorem matches_eval (room : Banks H W a b xs.length)
    (src : m 20 = a) (dst : m 21 = b) (size : m 22 = xs.length) (digits : m 23 = k)
    (read : Tape m a xs) (budget : k ≤ w)
    (keys : ∀ e ∈ xs, e.1 < 2^k) (weights : ∀ e ∈ xs, e.2.natAbs ≤ 2^w)
    (num : xs.length ≤ 2^w) (square : xs.length*xs.length ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ charge k xs.length ∧ Eval H W matchCount m t l ∧
      t 27 = ↑(pairCount xs) ∧ Tape t (SliceK.front a b k) (arrange xs k) ∧
      (∀ j, kept j → j < a ∨ a+2*xs.length ≤ j → j < b ∨ b+2*xs.length ≤ j → t j = m j) := by
  have fit : Fit w xs := fun e he =>
    ⟨Nat.le_trans (Nat.le_of_lt (keys e he)) (Nat.pow_le_pow_right (by decide) budget),
      weights e he⟩
  obtain ⟨s,l,time,run,state,out,save⟩ := sort_eval room src dst size digits read budget fit bits
  have perm := arrange_perm xs k
  have fr := SliceK.front_cases a b k
  have lo := room.src
  have hi := room.dst
  have first : 80 ≤ SliceK.front a b k := by omega
  have far : Addr H W (SliceK.front a b k+2*(arrange xs k).length) := by
    rw [perm.length_eq]
    rcases fr with h|h
    · exact room.last.down (by omega)
    · exact room.far.down (by omega)
  obtain ⟨t,l',more,work,ans,frame⟩ := count_eval (arrange_sorted keys)
    state.zero state.one state.src (by rw [perm.length_eq]; exact state.count)
    out first far (fun e he => fit e (perm.mem_iff.mp he))
    (by rwa [perm.length_eq]) (by rwa [perm.length_eq]) bits
  rw [perm.length_eq] at more
  rw [pairCount_perm perm] at ans
  refine ⟨_,_,by unfold charge; omega,run.seq work,ans,?_,?_⟩
  · exact tape_congr out (fun j hj _ => frame j (by omega))
  · intro j hj off₁ off₂
    unfold kept at hj
    exact (frame _ (by omega)).trans (save _ (by unfold safe; omega) off₁ off₂)

end MSSC.RAM.Flow.OrderK
