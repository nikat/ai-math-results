import DualColoring.BoundedEnd
import DualColoring.BoundedDispatch

/-!
# The decision theorem with expanded caps

The observation time counts both dispatches and the individual gates
of the compiled blocks, including every addition and multiplication
used to form a loop cap. The width and input layout are unchanged.
-/

namespace DualColoring.Uniform.Bounded
open VM.Scalar (Memory)
open VM.Scalar.Expanded (overhead Block)

def gateTrial (c : Code true) (d n k : Nat) (a : Array Bool) (xs : Vec) :
    Block (Word.width d n k) :=
  let w := Word.width d n k
  VM.Scalar.Expanded.execute (Word.ofNat w n) (Word.ofNat w k)
    (time d n k * overhead c) (.done (initial c w n k a xs))

def gateBit (c : Code true) (d n k : Nat) (G : Graph) (xs : List Nat) : Bool :=
  match gateTrial c d n k (matrix n G) xs.toArray with
  | .done (.ret _ (.num z) []) => z.val != 0
  | _ => false

theorem Stops.expanded {c : Code true} {d n k : Nat} {a : Array Bool} {xs : Vec}
    (h : Stops c d n k a xs) :
    ∃ (M : Memory (Word.width d n k)) (z : Word (Word.width d n k)),
      gateTrial c d n k a xs = .done (.ret M (.num z) []) ∧
      z.val = (solve n k a xs).val.toNat := by
  obtain ⟨M,z,e,hz⟩ := h
  unfold trial initial at e
  simp only [VM.Scalar.drive_eq] at e
  exact ⟨M,z,VM.Scalar.Expanded.finish e,hz⟩

theorem gate_budget {c : Code true} {d : Nat} (hd : VM.staticBound c ≤ d) (n k : Nat) :
    time d n k * overhead c ≤ time (d + (d+3)) n k := by
  have h : d+2 < 2^(d+2) := Nat.lt_two_pow_self
  have le : overhead c ≤ (n+2)^(d+3) := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) _)
    unfold overhead
    rw [Nat.pow_succ]
    omega
  unfold time
  rw [Nat.pow_add,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)

/-- A fixed program and width exponent suffice for every graph and
trial, with a program-dependent constant factor for the expanded gates. -/
theorem expanded_uniform_ram :
    ∃ (c : Code true) (d : Nat), VM.staticBound c ≤ d ∧
      ∀ n k : Nat, k ≤ n →
        time d n k * overhead c ≤ time (d + (d+3)) n k ∧
        (∀ (a : Array Bool) (xs : Vec), a.size = n*n → xs.size = n*n →
          (∀ x ∈ xs, x ≤ (128*(n+1))^2) →
          ∃ (M : Memory (Word.width d n k)) (z : Word (Word.width d n k)),
            gateTrial c d n k a xs = .done (.ret M (.num z) []) ∧
            z.val = (solve n k a xs).val.toNat) ∧
        RAM.Correct (List.range (generate n).1.tab.q) (List.range n) k
          (checked n (gateBit c d n k)) := by
  obtain ⟨c,hc⟩ := fixed
  obtain ⟨d,hd,hfit⟩ := VM.budget c (VM.staticBound c)
  refine ⟨c,d,hd,fun n k hk => ⟨gate_budget hd n k,?_,?_⟩⟩
  · exact fun a xs ha hs hx =>
      (run_program hk (hc n k hk) (hfit n k hk) a xs ha hs hx).expanded
  · apply correct_checked hk
    intro G xs len valid
    have h := run_program hk (hc n k hk) (hfit n k hk)
    obtain ⟨M,z,e,hz⟩ := (h (matrix n G) xs.toArray (matrix_size n G)
      (by simpa only [List.size_toArray]) (by simpa using valid)).expanded
    unfold gateBit answer
    rw [e]
    show (z.val != 0) = _
    rw [hz]
    cases (solve n k (matrix n G) xs.toArray).val <;> rfl

end DualColoring.Uniform.Bounded
