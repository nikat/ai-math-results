import MSSC.AxisFill
import MSSC.AxisHeader
import MSSC.AxisSetup

/-! One fixed RAM command builds the three input arrays from a
scaled refinement state. No mask address is needed at this point. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β k H W b r i d : Nat} {f g h : Table n} {m t : Mem}
  {j : Tint} {rev : Bool}

variable {ρ : Roles} {q : Nat}

def command := Cmd.seq setup (.seq fill header)

def digits (n β q : Nat) := n+(n+β+6)+2+q

structure Header (n β q : Nat) (m : Mem) : Prop where
  x : m 40 = ↑(132*2^n : Nat)
  y : m 41 = ↑(133*2^n : Nat)
  z : m 42 = ↑(134*2^n : Nat)
  bits : m 32 = digits n β q

def safe (i : Nat) :=
  (i < 2 ∨ i = 8 ∨ i = 9 ∨ 16 ≤ i) ∧ i ≠ 32 ∧ (i < 40 ∨ 42 < i)

instance (i : Nat) : Decidable (safe i) := by unfold safe; infer_instance

def Keeps (n : Nat) (m t : Mem) :=
  ∀ i, safe i → i < 132*2^n ∨ 135*2^n ≤ i → t i = m i

def cost (n β : Nat) := 33*2^n+4*(n+β)+72

theorem command_eval (s : Scale.Scaled β k f g m) (hk : k ≤ β)
    (p : Permutation m ρ) (logQ : m 49 = q)
    (last : Addr H W (135*2^n)) (bits : digits n β q + 4 ≤ W) :
    ∃ t l, l ≤ cost n β ∧ Eval H W command m t l ∧
      Values β k f g (minima n m) ρ t ∧ Header n β q t ∧
      Scale.Scaled β k f g t ∧ minima n t = minima n m ∧ Keeps n m t := by
  have pos := Nat.two_pow_pos n
  have width : n+β+12 ≤ W := by unfold digits at bits; omega
  obtain ⟨u,ev,z,o,N,M,keep⟩ := setup_eval s.arrays.size s.arrays.bits
    (last.down (by omega)) width
  obtain ⟨su,minu⟩ := scaled_frame s (t:=u) (fun i hi => keep i (by omega))
  have p' : Permutation u ρ :=
    ⟨(keep _ (by decide)).trans p.first,(keep _ (by decide)).trans p.second,
      (keep _ (by decide)).trans p.third⟩
  obtain ⟨v,l,time,run,vals,save⟩ := fill_eval su hk ⟨z,o,N,M⟩ p' last width
  rw [minu] at vals
  have low (j : Nat) (hj : j < 2 ∨ 16 ≤ j ∧ j ≤ 49) :=
    (save j (by unfold saved; omega) (by omega)).trans (keep j (by omega))
  obtain ⟨t,finish,x,y,w,dig,fr⟩ := header_eval ((save 15 (by decide) (by omega)).trans N)
    ((low _ (by decide)).trans s.arrays.size) ((low _ (by decide)).trans s.arrays.bits)
    ((low _ (by decide)).trans logQ) last bits
  have same : Keeps n m t := by
    intro i hi away
    unfold safe at hi
    exact (fr i (by omega) hi.2.1 hi.2.2).trans
      ((save i (by unfold saved; omega) away).trans (keep i hi.1))
  obtain ⟨st,mint⟩ := scaled_frame s (t:=t)
    (fun i hi => same i (by unfold safe; omega) (by omega))
  refine ⟨_,_,by unfold cost setupCost; omega,ev.seq (run.seq finish),
    ⟨?_,?_,?_⟩,⟨x,y,w,dig⟩,st,mint,same⟩
  · intro i
    exact (fr _ (by omega) (by omega) (by omega)).trans (vals.left i)
  · intro i
    exact (fr _ (by omega) (by omega) (by omega)).trans (vals.right i)
  · intro i
    exact (fr _ (by omega) (by omega) (by omega)).trans (vals.target i)

end MSSC.RAM.Flow.AxisK
