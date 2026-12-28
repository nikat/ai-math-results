import DualColoring.WordRAM
import DualColoring.DecisionRAM

/-!
# Word inputs and exact sampling

A draw is a uniform integer below q, where q is a power of two. The bank
uses exactly n² adjacency entries and n² such words. Reducing a prospective
draw modulo q is a low-bit mask and totalizes the machine off the sampling
domain.
-/
namespace DualColoring.RAM.Word
open Lean.Grind Binary Detection
variable (S : Supply)

def unpack (i : Nat) := decode S (i % S.values.length)

theorem enc_unpack (i : Nat) : enc S (unpack S i) = i % S.values.length :=
  enc_decode S (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (enc_lt S 0)))

theorem uniform : (List.range S.values.length).map (unpack S) = S.values := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,unpack,Nat.mod_eq_of_lt hj,
      decode,List.getElem?_eq_getElem hj,Option.getD_some]

theorem tape (m : Nat) :
    (assignments (List.range S.values.length) m).map (List.map (unpack S)) =
      assignments S.values m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [assignments, assignments, ← ih, List.flatMap_map, List.map_flatMap]
    congr 1
    funext xs
    conv => rhs; rw [← uniform S]
    simp only [Function.comp_def, List.map_map, List.map_cons]

def raw (V : List Nat) (G : Graph) (xs : List Nat) : Array Nat :=
  ((V.flatMap fun i => V.map fun j => if G.adj i j then enc S 1 else enc S 0) ++
    (List.range (V.length*V.length)).map fun i =>
      (xs[i]?.map (· % S.values.length)).getD (enc S 0)).reverse.toArray

theorem raw_eq (V : List Nat) (G : Graph) (xs : List Nat) :
    raw S V G xs = (image V G (xs.map (unpack S))).map (enc S) := by
  rw [image_layout]
  have bit_eq (b : Bool) : enc S (bit b) = if b then enc S 1 else enc S 0 := by
    cases b <;> rfl
  have draw (i : Nat) :
      enc S (((xs.map (unpack S))[i]?).getD 0) =
      (xs[i]?.map (· % S.values.length)).getD (enc S 0) := by
    rw [List.getElem?_map]
    cases xs[i]? <;> simp [enc_unpack]
  apply Array.ext'
  simp only [raw, Array.toList_map,List.toList_toArray,List.map_reverse,List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def,bit_eq,draw]


theorem transfer {V : List Nat} {k : Nat}
    {p : Graph → List S.carrier → Bool} {p' : Graph → List Nat → Bool}
    (ok : Correct S.values V k p)
    (sim : ∀ G xs, p' G xs = p G (xs.map (unpack S))) :
    Correct (List.range S.values.length) V k p' := by
  intro G
  constructor
  · intro no xs
    rw [sim]
    exact (ok G).1 no _
  · intro yes
    have h := (ok G).2 yes
    dsimp only at h ⊢
    rw [← tape S, List.countP_map, List.length_map] at h
    rw [show p' G = p G ∘ List.map (unpack S) from funext (sim G)]
    exact h

end DualColoring.RAM.Word
