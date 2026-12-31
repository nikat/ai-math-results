import MSSC.ButterflyBlocks
import MSSC.ButterflySetup

/-! One complete level of an in-place transform. Registers 8 and 9
holding the caller's bit counters are outside the scratch region. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

variable {n d r p H W w : Nat} {m : Mem} {b : Bin}

structure Regs (m : Mem) (p r d : Nat) : Prop where
  z : m 2 = 0
  o : m 3 = 1
  base : m 10 = p
  count : m 11 = r
  size : m 12 = ↑(2^d : Nat)
  num : m 13 = ↑(2^r : Nat)
  two : m 14 = 2

def stage (b : Bin) : Cmd := .seq setup (.seq (.loop 16 2 (pair b)) finish)

def Fixed (j : Nat) := j < 11 ∨ j = 14 ∨ j = 15 ∨ 22 < j

theorem stage_eval (lin : Linear b) (dim : n = d+1+r)
    {x : Cube n} (small : Small w x) (arr : Holds m p (level b d x))
    (reg : Regs m p (r+1) d)
    (far : 64 ≤ p) (last : Addr H W (p+2^n)) (bits : n+w+2 ≤ W) :
    ∃ t, Eval H W (stage b) m t (6+2^r*(9*2^d+7)) ∧
      Regs t p r (d+1) ∧ Holds t p (level b (d+1) x) ∧
      (∀ j, Fixed j → (j < p ∨ p+2^n ≤ j) → t j = m j) := by
  have size (v : Nat) (le : v ≤ n) : Addr H W (2^v) :=
    last.down (Nat.le_trans (Nat.pow_le_pow_right (by decide) le) (Nat.le_add_left ..))
  have src := last.down (j:=p) (Nat.le_add_right ..)
  have a := size r (by omega)
  obtain ⟨s,init,num,cnt,ptr,keep⟩ := setup_eval reg.z reg.two reg.base reg.num far src a
  have copy : Holds s p (level b d x) :=
    arr.frame (fun j hj _ => keep _ (by omega) (by omega) (by omega))
  have zero (j : Nat) (hj : j < 13) : s j = m j := keep j (by omega) (by omega) (by omega)
  have count : s 16 = ↑(0+2^r : Nat) := by rw [Nat.zero_add,cnt]
  obtain ⟨u,each,stop,_,vals,out⟩ := blocks lin dim small copy
    ((zero 2 (by decide)).trans reg.z) ((zero 3 (by decide)).trans reg.o)
    ((zero 12 (by decide)).trans reg.size) count ptr far last (by rw [Nat.zero_add]; exact a) bits
  have scan := each.finish (src.down (by omega)) (by rw [stop]; decide)
  have lower (j : Nat) (hj : j < 13) : u j = m j :=
    (out j (by omega) (by omega)).trans (zero j hj)
  obtain ⟨t,fin,remain,len,save⟩ := finish_eval
    ((lower 3 (by decide)).trans reg.o) ((lower 11 (by decide)).trans reg.count)
    ((lower 12 (by decide)).trans reg.size) (src.down (by omega))
    (a.down (Nat.le_of_lt Nat.lt_two_pow_self)) (size (d+1) (by omega))
  have same (j : Nat) (hj : Fixed j) (away : j < p ∨ p+2^n ≤ j) : t j = m j := by
    unfold Fixed at hj
    rw [save _ (by omega) (by omega),out _ (by omega) away,
      keep _ (by omega) (by omega) (by omega)]
  have low (j : Nat) (hj : j < 11 ∨ j = 14) := same j (by unfold Fixed; omega) (by omega)
  refine ⟨t,?_,⟨(low 2 (by omega)).trans reg.z,(low 3 (by omega)).trans reg.o,
    (low 10 (by omega)).trans reg.base,remain,len,?_,(low 14 (by omega)).trans reg.two⟩,
    vals.frame (fun j hj _ => save _ (by omega) (by omega)),same⟩
  · rw [show 6+2^r*(9*2^d+7) = 3+(2^r*(9*2^d+7)+1+2) by omega]
    exact init.seq (scan.seq fin)
  · rw [save 13 (by decide) (by decide),out 13 (by omega) (by omega),num]

end MSSC.RAM.Flow.Butterfly
