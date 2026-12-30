import DualColoring.DirectTrial

/-!
# Exact fair-coin semantics

The binary strings are used only to state the distribution. The executable
reader splits the input into consecutive blocks and decodes each one least
significant bit first. Its pushforward equals the assignment list, including
the order and all multiplicities.
-/

namespace DualColoring.Direct
open Detection

def coins (n : Nat) := assignments [false,true] n

def word : List Bool → Nat
  | [] => 0
  | b::bs => 2*word bs + b.toNat

def blocks (c : Nat) : Nat → List Bool → List Nat
  | 0, _ => []
  | t+1, bs => word (bs.take c) :: blocks c t (bs.drop c)

theorem coin_count (n : Nat) : (coins n).length = 2^n := assignments_length _ _

theorem range_double (n : Nat) :
    (List.range n).flatMap (fun i => [2*i,2*i+1]) = List.range (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,
      List.range_succ,List.range_succ]
    simp

theorem word_uniform (c : Nat) : (coins c).map word = List.range (2^c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.pow_succ',← range_double,← ih,List.flatMap_map,coins,assignments,List.map_flatMap]
    simp [coins,word]

theorem coin_append (m n : Nat) : coins (m+n) =
    (coins m).flatMap fun tail => (coins n).map fun head => head ++ tail := by
  induction n with
  | zero => simp [coins,assignments]
  | succ n ih =>
    change (coins (m+n)).flatMap (fun l => [false::l,true::l]) = _
    rw [ih,List.flatMap_assoc]
    simp [coins,assignments,List.flatMap_map,List.map_flatMap]

theorem blocks_uniform (c t : Nat) : (coins (t*c)).map (blocks c t) = tapes c t := by
  induction t with
  | zero => rw [Nat.zero_mul]; rfl
  | succ t ih =>
    rw [Nat.succ_mul,coin_append,List.map_flatMap,tapes,assignments,
      ← show (coins (t*c)).map (blocks c t) = assignments _ _ from ih,
      List.flatMap_map]
    congr 1
    funext tail
    rw [List.map_map,← word_uniform,List.map_map]
    apply List.map_congr_left
    intro head h
    have e : head.length = c := Grid.assignment_length h
    simp only [Function.comp_apply,blocks,List.take_left' e,List.drop_left' e]

theorem blocks_length (c t : Nat) (bs : List Bool) : (blocks c t bs).length = t := by
  induction t generalizing bs with
  | zero => rfl
  | succ t ih => simp [blocks,ih]

theorem bit_limit_poly (k : Nat) : bitLimit k ≤ k * (8+3*(k+2)) := by
  have h := Nat.log2_le_self (k+1)
  exact Nat.mul_le_mul_left _ (by omega)

end DualColoring.Direct
