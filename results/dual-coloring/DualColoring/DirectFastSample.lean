import DualColoring.DirectFastDecode
import DualColoring.DirectCoins

/-!
# A table of power sums and a complete reduced trial

For each exponent, zip the current powers with the original samples.
The array is computed once. An extra cell defines the otherwise irrelevant
weight of pairs outside the edge list, to make the program equations total.
-/

namespace DualColoring.Direct.Fast
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Binary Circuit Sieve
open Uniform (Work tick)

variable {F : Type} [Field F]

def sums (xs : List F) : Nat → Work (List F × List F)
  | 0 => tick 8 (xs,[])
  | p+1 => do
    let b ← sums xs p
    tick (32*(xs.length+1)) (b.1.zipWith (· * ·) xs, total b.1 id :: b.2)

theorem sums_val (xs : List F) (n : Nat) :
    (sums xs n).val = (xs.map (· ^ (n+1)),
      ((List.range n).map (fun i => Grid.powerSum xs (i+1))).reverse) := by
  induction n with
  | zero =>
    simp [sums,pow_one]
  | succ n ih =>
    rw [sums,Uniform.bind_val,Uniform.tick_val,ih,List.range_succ]
    simp only [List.zipWith_map_left,List.zipWith_self,List.map_append,List.map_singleton,
      List.reverse_append,List.reverse_singleton,List.singleton_append,total_map,id_eq,
      Grid.powerSum,pow_succ]

theorem sums_cost (xs : List F) (n : Nat) :
    (sums xs n).cost = 8+n*(32*(xs.length+1)) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [sums,Uniform.bind_cost,Uniform.tick_cost,ih,Nat.succ_mul n,Nat.add_assoc]

variable (K : Kernel)

def weights (xs : List F) : Work (Edge → F) := do
  let es ← tick (64*(K.N+1)^2) (edges K.G K.N)
  let b ← sums xs (es.length+1)
  let arr ← tick (16*(es.length+2)) b.2.reverse.toArray
  tick 4 (fun e => arr[es.idxOf e]?.getD 0)

theorem weights_val (xs : List F) : (weights K xs).val = powers K xs := by
  funext e
  have h : (edges K.G K.N).idxOf e < (edges K.G K.N).length+1 :=
    Nat.lt_succ_of_le List.idxOf_le_length
  simp only [weights,Uniform.bind_val,Uniform.tick_val,sums_val,List.reverse_reverse,
    List.getElem?_toArray,List.getElem?_map,List.getElem?_range h,
    Option.map_some,Option.getD_some,powers,number]

def weightBudget (n t m : Nat) :=
  64*(n+1)^2 + (8+(m+1)*(32*(t+1)) + (16*(m+2)+4))

theorem weights_cost (xs : List F) :
    (weights K xs).cost = weightBudget K.N xs.length (M K) := by
  simp only [weights,Uniform.bind_cost,Uniform.tick_cost,Uniform.tick_val,
    sums_cost,weightBudget,M]

def setupRate (q : Nat) := 512*(q+1)^2

def sample (xs : List Nat) : Work (Option Blocks) :=
  let d := degree K
  let S := fieldFor d
  let L := arithmetic d
  let C := Coding.trial d
  let a := fun i => (C.get i).val
  let z := Uniform.walk xs C.get
  let b := weights K z.val
  let p := solve S K L.view.tab a b.val
  ⟨p.val,setupRate (alphabet d) + L.setup + (1+L.price)*(z.cost+b.cost+p.cost)⟩

theorem sample_val (xs : List Nat) : (sample K xs).val = Direct.sample K xs := by
  have e (i : Nat) : ((Coding.trial (degree K)).get i).val = label (degree K) i :=
    (Coding.trial (degree K)).decode i
  simp only [sample,weights_val,Uniform.walk_val,e,solve_val _ _ _ _ _ (arithmetic_eq _),
    Direct.sample,trial]

def setupWork (q b : Nat) := setupRate q + 64*b^3
def arithmeticRate (b : Nat) := 1+64*b^3
def initWork (b n t m : Nat) := t*(32*b+4) + weightBudget n t m
def solveRate (b n t m : Nat) := 64*(t+1)*(m+n+1)*passRate b n t m

def kernelRate (q b n t m : Nat) :=
  setupWork q b + arithmeticRate b*(initWork b n t m + solveRate b n t m)

theorem sample_cost (ht : 0<K.t) (sm : K.N ≤ 2*M K)
    {xs : List Nat} (len : xs.length = K.t) :
    (sample K xs).cost ≤ kernelRate (alphabet (degree K))
      (fieldFor (degree K)).bits K.N K.t (M K)*2^K.t := by
  let d := degree K
  let S := fieldFor d
  let C := Coding.trial d
  let z := Uniform.walk xs C.get
  have cost := arithmetic_bits d
  have a : setupRate (alphabet d)+(arithmetic d).setup ≤ setupWork (alphabet d) S.bits := by
    unfold setupWork S; omega
  have b : 1+(arithmetic d).price ≤ arithmeticRate S.bits := by
    unfold arithmeticRate S; omega
  have pos : 0<2^K.t := Nat.pow_pos (by decide)
  have read : z.cost ≤ K.t*(32*S.bits+4) := by
    rw [← len]
    exact Uniform.walk_bound _ _ (fun i _ => Nat.le_trans (Nat.le_add_right _ 16) (C.get_cost i))
  have w : (weights K z.val).cost = weightBudget K.N K.t (M K) := by
    rw [weights_cost,show z.val.length = K.t by simp [z,len]]
  have p : (solve S K (arithmetic d).view.tab (fun i => (C.get i).val)
      (weights K z.val).val).cost ≤ solveRate S.bits K.N K.t (M K)*2^K.t := by
    rw [solveRate,Nat.mul_assoc (64*(K.t+1)*(M K+K.N+1))]
    apply solve_cost S K _ _ _ (arithmetic_eq d)
    change Labels K (fastLabel d)
    rw [fastLabel_eq]
    exact sampling_labels K ht sm
  rw [kernelRate,Nat.add_mul,Nat.mul_assoc (arithmeticRate _),Nat.add_mul (initWork _ _ _ _)]
  exact Nat.add_le_add (Nat.le_trans a (Nat.le_mul_of_pos_right _ pos)) (Nat.mul_le_mul b
    (Nat.add_le_add (Nat.le_trans (Nat.add_le_add read (Nat.le_of_eq w))
      (Nat.le_mul_of_pos_right _ pos)) p))

end DualColoring.Direct.Fast
