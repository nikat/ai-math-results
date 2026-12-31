import MSSC.OrderFetch
import MSSC.OrderTally
import MSSC.OrderState

/-! Process a sorted stream in one pass. The number of records
bounds each side counter. Its square bounds the number of pairs. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

def sweep := Cmd.loop 22 2 (.seq fetch tally)

theorem sweep_eval {u : Tally} (counted : Counted ys u) (low : ∀ e ∈ xs, u.lastKey ≤ e.1)
    (sorted : xs.Pairwise (fun e f => e.1 ≤ f.1))
    (old : Registers m u) (zero : m 2 = 0) (one : m 3 = 1) (src : m 20 = a)
    (size : m 22 = xs.length) (tape : Tape m a xs)
    (lo : 80 ≤ a) (last : Addr H W (a+2*xs.length)) (fit : Fit w xs)
    (total : ys.length+xs.length ≤ N) (num : N ≤ 2^w) (square : N*N ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ 22*xs.length+1 ∧ Eval H W sweep m t l ∧
      Registers t (xs.foldl tallyStep u) ∧ (∀ j, j < 13 ∨ 27 < j → t j = m j) := by
  have reg := last.down (j:=27) (by omega)
  induction xs generalizing m a u ys with
  | nil =>
    exact ⟨_,1,by simp,.done (reg.down (by decide)) (by rw [size]; simp),old,fun _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨key,val⟩ := e
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have next : u.lastKey ≤ key := low _ List.mem_cons_self
    have counted' := counted.push (x:=(key,val)) next
    have count' : (ys++[(key,val)]).length+xs.length ≤ N := by
      simp only [List.length_cons] at total
      rw [List.length_append,List.length_singleton]
      omega
    have small : (ys++[(key,val)]).length ≤ N := by omega
    obtain ⟨l,r,bound⟩ := counted'.bounds
    obtain ⟨hk,hv⟩ := fit (key,val) List.mem_cons_self
    obtain ⟨idx,payload,tail⟩ := tape
    rw [List.length_cons] at size last ⊢
    obtain ⟨s,read,k,v,ptr,rem,fr⟩ := fetch_eval src size one idx payload lo last hk hv bits
    have same (j : Nat) (hj : j < 13 ∨ 22 < j) : s j = m j :=
      fr j (by omega) (by omega) (by omega) (by omega)
    have state : Registers s u := by
      unfold Registers
      rw [same 24 (by decide),same 25 (by decide),same 26 (by decide),same 27 (by decide)]
      exact old
    have side := Nat.le_trans small num
    obtain ⟨v',cost,time,body,now,keep⟩ := tally_eval (e:=(key,val)) state
      ((same _ (by decide)).trans zero) ((same _ (by decide)).trans one) k v next reg hk
      (Nat.le_trans l side) (Nat.le_trans r side)
      (Nat.le_trans bound (Nat.le_trans (Nat.mul_le_mul small small) square)) bits
    have frame (j : Nat) (hj : j < 13 ∨ 27 < j) : v' j = m j :=
      (keep j (by omega)).trans (same j (by omega))
    have z := (frame 2 (by decide)).trans zero
    obtain ⟨t,l',limit,run,out,save⟩ := ih counted'
      (by rw [tallyStep_key]; exact first) rest now z ((frame _ (by decide)).trans one)
      ((keep _ (by decide)).trans ptr) ((keep _ (by decide)).trans rem)
      (tape_congr tail (fun j hj _ => frame j (by omega))) (by omega)
      (last.down (by omega)) (fun e he => fit e (List.mem_cons_of_mem _ he)) count'
    exact ⟨_,_,by omega,.again (reg.down (by decide)) (by omega) (read.seq body)
      (reg.down (by decide)) (Int.le_of_eq z) run,out,
      fun j hj => (save j hj).trans (frame j hj)⟩

end MSSC.RAM.Flow.OrderK
