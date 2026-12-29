import DualColoring.BoundedEnd
import DualColoring.BoundedDispatch

/-!
# One fixed, bounded-word program for Dual Coloring

The trial runs the one-query word-memory transition. The certificate
also bounds the number of expanded dispatch and gate steps, including
the multiplications used for polynomial loop caps. Its constant is
independent of both dimensions. Both observations agree at every
dispatch boundary.
-/
namespace DualColoring.Uniform.Bounded
open VM (rom staticBound)
open VM.Scalar.Expanded (overhead)

def PrefixOK (c : Code true) (d n k : Nat) (a : Array Bool) (xs : Vec) (j : Nat) : Prop :=
  let w := Word.width d n k
  let u := trial c d n k a xs j
  ControlOK c u ∧
    ∃ i, i ≤ j * overhead c ∧
      VM.Scalar.Expanded.execute (Word.ofNat w n) (Word.ofNat w k) i
        (.done (initial c w n k a xs)) = .done u

theorem prefix_ok {c : Code true} {d : Nat} (hd : staticBound c ≤ d)
    (n k : Nat) (a : Array Bool) (xs : Vec) (j : Nat) :
    PrefixOK c d n k a xs j := by
  refine ⟨control_trial hd n k a xs j,?_⟩
  simp only [trial,initial,VM.Scalar.drive_eq]
  exact VM.Scalar.Expanded.simulate ..

/-- A single program is fixed before either dimension. The word width
is k + d * (floor(log2(n+2)) + 1) + 1, with two more bits for physical
addresses and scalar memory. The random input has n² independent
b-bit entries. The error on a yes-instance is strictly below 1/128. -/
theorem uniform_word_ram :
    ∃ (c : Code true) (d : Nat), staticBound c ≤ d ∧
      ∀ n : Nat, ∃ b : Nat, 128*(n+1) ≤ 2^b ∧ 2^b ≤ (128*(n+1))^2 ∧
      ∀ k : Nat, k ≤ n →
        b ≤ Word.width d n k ∧
        (∀ a xs j, PrefixOK c d n k a xs j) ∧
        Runs c d n k ∧
        RAM.Correct (List.range (2^b)) (List.range n) k (checked n (bit c d n k)) := by
  obtain ⟨c,hc⟩ := fixed
  obtain ⟨d,hd,h⟩ := VM.budget c (staticBound c)
  refine ⟨c,d,hd,fun n => ?_⟩
  let S := Binary.sampleField n
  have hb := Binary.sample_bounds n
  have low : 128*(n+1) ≤ 2^S.bits := by rw [← S.order]; exact hb.1
  have high : 2^S.bits ≤ (128*(n+1))^2 := by rw [← S.order]; exact hb.2
  refine ⟨S.bits,low,high,fun k hk => ?_⟩
  have space := h n k hk
  have ok := run_program hk (hc n k hk) space
  refine ⟨?_,prefix_ok hd n k,ok,?_⟩
  · have room := space.2.2.2.2
    have e := Heap.input_scalar_bound n
    apply Nat.le_of_not_lt
    intro bad
    have q := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    omega
  · rw [← S.order,← generate_order]
    exact runs_correct hk ok

end DualColoring.Uniform.Bounded
