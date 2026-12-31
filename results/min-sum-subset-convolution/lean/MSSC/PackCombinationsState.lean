import MSSC.PackCombinationsInverse

/-! A high-to-low traversal of the two Pascal branches. The prefix,
remaining quota and local index always fit in three fields. -/
namespace MSSC.Edition2.Combinations
open Covering.Quota

structure State where
  out : Nat
  num : Nat
  idx : Nat

def State.next (s : State) (p : Nat) : State :=
  if s.idx < ways p s.num then s
  else ⟨s.out+2^p,s.num-1,s.idx-ways p s.num⟩

def run (d a i : Nat) : Nat → State
  | 0 => ⟨0,a,i⟩
  | j+1 => (run d a i j).next (d-(j+1))

theorem state_correct (d a i j : Nat) (le : j ≤ d) :
    let s := run d a i j
    s.out + unrank (d-j) s.num s.idx = unrank d a i := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have prev := ih (by omega)
    dsimp only at prev ⊢
    rw [show d-j = d-(j+1)+1 by omega,unrank] at prev
    rw [run,State.next]
    split
    · rename_i h
      rw [ite_eq_left h] at prev
      exact prev
    · rename_i h
      rw [ite_eq_right h] at prev
      dsimp only
      omega

theorem result (d a i : Nat) : (run d a i d).out = unrank d a i := by
  simpa [unrank] using state_correct d a i d (Nat.le_refl _)

def State.Fits (s : State) (d : Nat) :=
  s.out < 2^d ∧ s.num < 2^d ∧ s.idx < 2^d

theorem state_fits {d a i : Nat} (hi : i < ways d a) {j : Nat} (le : j ≤ d) :
    (run d a i j).Fits d := by
  have hnum := (ways_pos d a).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have a0 := Nat.lt_of_le_of_lt hnum Nat.lt_two_pow_self
  have i0 := Nat.lt_of_lt_of_le hi (ways_le ..)
  have b : (run d a i j).num ≤ a ∧ (run d a i j).idx ≤ i := by
    clear le
    induction j with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | succ j ih =>
      rw [run,State.next]
      split
      · exact ih
      · dsimp only; omega
  have eq := state_correct d a i j le
  have small := unrank_lt hi
  unfold State.Fits
  dsimp only at eq
  omega

def State.pack (s : State) (d : Nat) := s.out+2^d*(s.idx+2^d*s.num)

theorem unpack {s : State} {d : Nat} (h : s.Fits d) :
    s.pack d % 2^d = s.out ∧ s.pack d / 2^d % 2^d = s.idx ∧
    s.pack d / 2^d / 2^d = s.num := by
  rcases h with ⟨x,_,i⟩
  simp only [State.pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt x,Nat.zero_add,
    Nat.mod_eq_of_lt i,Nat.div_eq_of_lt i,and_self]

theorem pack_lt {s : State} {d : Nat} (h : s.Fits d) : s.pack d < 2^(d+(d+d)) := by
  have cat (x y k : Nat) (a : x < 2^d) (b : y < 2^k) : x+2^d*y < 2^(d+k) := by
    have r := Nat.mul_le_mul_left (2^d) b
    rw [Nat.mul_succ,← Nat.pow_add] at r
    omega
  exact cat _ _ _ h.1 (cat _ _ _ h.2.2 h.2.1)

end MSSC.Edition2.Combinations
