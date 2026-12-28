import DualColoring.WordBounds
import DualColoring.TapeRAM

/-!
# Nonuniform word RAM theorem for Dual Coloring

One safe straight-line program per pair of dimensions, with fixed read-only
tables. A zero test follows the last instruction. The cost includes an
allowance for loading the instruction and table images, the input matrix
and the random tape. It excludes the computation of the program image.
-/
namespace DualColoring.RAM.Word
open Lean.Grind Binary

structure Program where
  code : List (Instr Nat)
  out : Arg Nat

variable (S : Supply) (V : List Nat) (P : Program)

/-- Five words per instruction and one per table cell. Reserve ten steps
per input pair for reading a bit and a draw and initializing both cells.
The constant covers the final output read, comparison and termination. -/
def overhead (n : Nat) : Nat :=
  5 * P.code.length + (tables S).add.size + (tables S).mul.size + 10 * (n*n) + 10

def trial (G : Graph) (xs : List Nat) : Bool × Nat :=
  let r := metered (tables S) (raw S V G xs) P.code
  (decide (P.out.load r.1 ≠ enc S 0), r.2 + overhead S P V.length)

def accept (G : Graph) (xs : List Nat) : Bool := (trial S V P G xs).1

/-- Total size including program, tables, input, fresh cells and output descriptor. -/
def footprint (n : Nat) : Nat :=
  5 * P.code.length + (tables S).add.size + (tables S).mul.size +
    2 * (n*n) + P.code.length + 10

def width (n k : Nat) := k + 33 + 8 * (Nat.log2 (n+1)+1) + 1

def Spec (k : Nat) : Prop :=
  P.code.length ≤ lengthBound V.length k ∧
  footprint S P V.length ≤ ticks V.length k ∧
  Safe (2*(V.length*V.length)) P.code ∧
  Fits S.values.length (2*(V.length*V.length)+P.code.length) P.out ∧
  (∀ G xs, Checked (tables S) (raw S V G xs) P.code ∧
    (trial S V P G xs).2 ≤ ticks V.length k) ∧
  Correct (List.range S.values.length) V k (accept S V P)

theorem cost {n k : Nat} (le : P.code.length ≤ lengthBound n k)
    (q : S.values.length ≤ maxOrder n) (buf : Array Nat) :
    footprint S P n ≤ ticks n k ∧
    (metered (tables S) buf P.code).2 + overhead S P n ≤ ticks n k := by
  have h := metered_bound (tables S) buf P.code
  have q2 := Nat.pow_le_pow_left q 2
  have sz := tables_size S
  unfold footprint overhead ticks
  omega

theorem compile {k : Nat} (nv : V.Nodup) (valid_k : k ≤ V.length)
    (lo : 128 * (V.length+1) ≤ S.values.length) (hi : S.values.length ≤ maxOrder V.length) :
    ∃ P, Spec S V P k := by
  obtain ⟨p,o,len,sf,ok,cert⟩ := arithmetic_decision S V k nv valid_k lo hi
  let Q : Program := ⟨p.map (instr S),arg S o⟩
  have count : Q.code.length ≤ lengthBound V.length k := by
    simpa only [Q,List.length_map] using len
  have safeInput (G : Graph) (xs : List S.carrier) : Safe (image V G xs).size p := by
    rw [image_size]; exact sf
  have last (G : Graph) (xs : List S.carrier) : o.valid ((image V G xs).size+p.length) := by
    rw [image_size]; exact ok
  refine ⟨Q,count,(cost S Q count hi #[]).1,safe S sf,?_,?_,?_⟩
  · simp only [Q,List.length_map]
    exact arg_fits S ok
  · intro G xs
    refine ⟨?_,(cost S Q count hi (raw S V G xs)).2⟩
    rw [raw_eq]
    exact checked S _ _ (safeInput G _)
  · refine transfer S cert ?_
    intro G xs
    have ne (z : S.carrier) : (enc S z ≠ enc S 0) ↔ z ≠ 0 :=
      ⟨fun h h0 => h (congrArg _ h0),fun h h0 => h (enc_injective S h0)⟩
    simp only [accept,trial,Q,metered_eq,raw_eq,
      simulate S _ _ _ (safeInput G _) (last G _),check,ne]

/-- The shape is fixed before the graph and random bits. The instruction
and data words fit the stated width, with a common bound on counted
execution and footprint. The field and both tables are specified by n. -/
theorem word_ram (n k : Nat) (valid_k : k ≤ n) :
    let K := sampleField n
    K.values.length = 2^K.bits ∧ K.values.length ≤ maxOrder n ∧
    ticks n k ≤ 2^33 * (n+1)^8 + 832 * (n+1)^6 * 2^k ∧
    ticks n k ≤ 2^33 * (n+1)^8 * 2^k ∧ ticks n k < 2^(width n k) ∧
    ∃ P, Spec K (List.range n) P k := by
  obtain ⟨lo,hi⟩ := sample_bounds n
  refine ⟨(sampleField n).order,hi,split_bound n k valid_k,ticks_bound n k valid_k,word_bound n k valid_k,?_⟩
  refine compile (sampleField n) (List.range n) List.nodup_range ?_ ?_ ?_
  · rw [List.length_range]
    exact valid_k
  · rw [List.length_range]
    exact lo
  · rw [List.length_range]
    exact hi

end DualColoring.RAM.Word
