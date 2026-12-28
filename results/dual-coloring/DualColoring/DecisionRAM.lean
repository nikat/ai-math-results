import DualColoring.GraphRAM

/-!
# Indexed RAM decision and error bound

The instruction stream, literals and output register can depend on the
dimensions. They are fixed before the adjacency matrix and random tape are
supplied. A full tape has n² independent field elements.
-/

namespace DualColoring.RAM
open Lean.Grind Binary Detection Sieve

variable {F : Type} [Field F]

def image (V : List Nat) (G : Graph) (xs : List F) : Array F :=
  ((input F V).bank.map (fun x => x (G,xs))).reverse.toArray

theorem image_size (V : List Nat) (G : Graph) (xs : List F) :
    (image V G xs).size = 2 * (V.length * V.length) := by
  simp only [image,List.size_toArray,List.length_reverse,List.length_map,input_size]

/-- Contents in operand order, before reversing for offsets from the last cell. -/
theorem image_layout (V : List Nat) (G : Graph) (xs : List F) :
    image V G xs =
      ((V.flatMap fun i => V.map (fun j => (bit (G.adj i j) : F))) ++
        (List.range (V.length * V.length)).map (fun i => xs[i]?.getD 0)).reverse.toArray := by
  simp only [image, input, List.map_append,List.map_flatMap,List.map_map,Function.comp_def]

def Correct {K : Type} (values : List K) (V : List Nat) (k : Nat)
    (p : Graph → List K → Bool) : Prop :=
  ∀ G : Graph,
    (¬ G.Colorable V (V.length-k) → ∀ xs, p G xs = false) ∧
    (G.Colorable V (V.length-k) →
      let s := assignments values (V.length*V.length)
      128 * (s.length - s.countP (p G)) < s.length)

variable [DecidableEq F]

def zeroTest (ct : ∀ z : F, z+z=0) (values : List F) (nd : values.Nodup)
    (V : List Nat) (k : Nat) (G : Graph) (xs : List F) :=
  decide (score ct values nd V k (G,xs) ≠ 0)

theorem correct_score (ct : ∀ z : F, z+z=0) (values : List F) (nd : values.Nodup)
    (V : List Nat) (k : Nat) (nv : V.Nodup) (valid : k ≤ V.length)
    (lo : 128 * (V.length+1) ≤ values.length) :
    Correct values V k (zeroTest ct values nd V k) := by
  intro G
  let X : Input := ⟨G,V,k,nv,valid⟩
  have order_le : X.N ≤ V.length := X.order
  have size : 128 * (X.N+1) ≤ values.length := by omega
  have big : X.N ≤ values.length := by omega
  let D := residual ct X.reduced X.rank X.degree values nd big
  have eq : zeroTest ct values nd V k G = D.accept := by
    funext xs
    unfold zeroTest score scoreAt
    dsimp only
    split
    · rfl
    · rename_i bad
      exact False.elim (bad ⟨X.degree,big⟩)
  rw [eq]
  constructor
  · intro no
    exact D.reject (fun part => no (X.reduction.mpr part))
  · intro yes
    have h := D.hit_bound ct (point_injective nd big) values nd size X.rank
      (X.reduction.mp yes)
    have le := Nat.le_trans (names_le X.N) (Nat.mul_le_mul order_le order_le)
    refine pad_hits values le D.accept ?_ ?_ (by omega)
    · intro xs
      unfold Setup.accept
      rw [← tag_take (names X.N) xs]
    · rw [assignments_length]
      exact h

def check (V : List Nat) (p : List (Instr F)) (out : Arg F) (G : Graph) (xs : List F) :=
  decide (out.load (runArray (image V G xs) p) ≠ 0)

theorem arithmetic_decision (S : Supply) (V : List Nat) (k : Nat)
    (nv : V.Nodup) (valid : k ≤ V.length)
    (lo : 128 * (V.length+1) ≤ S.values.length) (hi : S.values.length ≤ maxOrder V.length) :
    ∃ (p : List (Instr S.carrier)) (out : Arg S.carrier),
      p.length ≤ lengthBound V.length k ∧
      Safe (2 * (V.length*V.length)) p ∧
      out.valid (2 * (V.length*V.length)+p.length) ∧
      Correct S.values V k (check V p out) := by
  obtain ⟨p,out,le,safe,ok,run⟩ :=
    (all_graphs S.param.ct S.values S.distinct S.complete V k nv valid lo hi).arrayProgram
  rw [input_size] at safe ok
  refine ⟨p,out,le,safe,ok,?_⟩
  have eq : check V p out = zeroTest S.param.ct S.values S.distinct V k := by
    funext G xs
    unfold check image zeroTest
    rw [run (G,xs)]
  rw [eq]
  exact correct_score S.param.ct S.values S.distinct V k nv valid lo

end DualColoring.RAM
