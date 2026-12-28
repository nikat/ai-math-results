import SerialTag32.CompactTheorem
import SerialTag32.LowerBound

/-! Numeric table cross-check and the general lower bound specialized
to this concrete effective encoder. -/
namespace SerialTag32.Compact

/-- Numeric append_ids in the manuscript alphabet order, with E at 0. -/
def appendIds : List (List Nat) :=
  [[],[1,3],[5,3],[0,4,0],
   [1,5],[0,2,0],[7,0],[10,23],
   [9,0],[13,14],[6,11],[12,12],
   [7,7],[8,15],[8,16],[31,18],
   [18,17],[0,9,0,9],[9,22],[20,0],
   [0,10,23],[22,0],[26,27],[19,24],
   [25,25],[20,20],[21,28],[21,29],
   [0,31,18],[31,30],[22,22,0,22],[22,9]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem table_ids : alphabet.map (fun a => (prod a).map (alphabet.idxOf ·)) = appendIds := by
  decide

theorem functional : Lower.Functional Codec.Exact := by
  rintro w u v x y ⟨i,_,_,a,_⟩ ⟨j,_,_,b,_⟩
  have e := (a i).symm.trans (b i)
  by_cases h : i = j
  · simpa [h] using e
  · simp [h] at e

theorem lower (m n : Nat) (large : 1024 ≤ m) :
    ∃ i, i+1 ≤ m ∧ ∃ (p : Source.Program (i+1)) (x y : Bits),
      x.length+y.length = n ∧ D m + n ≤ 12288*(Compact.input p x y).length := by
  let E : Lower.Encoder Letter := fun _ p x y => Compact.input p x y
  have h : Lower.Correct alphabet E Codec.Exact := by
    intro i p x y u v h
    exact ⟨fun a _ => (tableSpec.2.2.1 a).1,(universal.2.2.2 i p x y).1 u v h⟩
  have l := Lower.witness alphabet E Codec.Exact functional h (by decide) m n large
  rw [tableSpec.1] at l
  exact l

theorem optimal (m n : Nat) (large : 1024 ≤ m) :
    Lower.Bound (fun _ p x y => Compact.input p x y) m n (2*10^27 * (D m+n)) ∧
    (∃ i, i+1 ≤ m ∧ ∃ (p : Source.Program (i+1)) (x y : Bits),
      x.length+y.length = n ∧ D m + n ≤ 12288*(Compact.input p x y).length) := by
  refine ⟨?_,lower m n large⟩
  intro i l p x y e
  have a := (upper.2.2.2.1 i p x y).2.1
  have b : D (i+1) ≤ D m := Nat.mul_le_mul l ((Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)))
  exact Nat.le_trans a (by omega)

end SerialTag32.Compact
