import DualColoring.BoundedWordRAM
import DualColoring.BoundedExpanded

/-!
# Computing the sampling width before drawing any random words

The sampler starts with an empty heap and the single dimension n.
Its fixed polynomial program computes the field order and takes log2.
We count both scalar transitions and expanded gate steps. In the joint
theorem the alphabet in the error bound uses the observed output word
of this deterministic program.
-/

namespace DualColoring.Uniform.Bounded
open Machine (put)
open VM (staticBound)
open VM.Scalar (Memory)
open VM.Scalar.Expanded (overhead)

attribute [local irreducible] Binary.sampleField

private def samplerContext : Ctx :=
  ⟨Nat,id,fun _ => 0,fun n => Nat.zero_le n,fun n => .num n⟩

/-- The code has polynomial grade and no input tape. -/
theorem sampler_fixed :
    ∃ c : Code false, ∀ n : Nat,
      c.run n 0 (.num n) = .num (Binary.sampleField n).bits := by
  have hn : P samplerContext samplerContext.n := ⟨.arg,fun _ => rfl⟩
  obtain ⟨c,hc⟩ := (Real.generate hn).order.log
  refine ⟨c,fun n => ?_⟩
  have hc_n := hc n
  change c.run n 0 (.num n) = .num (generate n).1.tab.q.log2 at hc_n
  rw [generate_order,(Binary.sampleField n).order,Nat.log2_two_pow] at hc_n
  exact hc_n

def samplerInitial (c : Code false) (w n : Nat) : VM.Scalar.State w :=
  .enter (VM.Scalar.input (Heap.reset w)) (.up c) (.num (Word.ofNat w n)) []

def samplerTrial (c : Code false) (d n j : Nat) : VM.Scalar.State (Word.width d n 0) :=
  let w := Word.width d n 0
  VM.Scalar.drive (Word.ofNat w n) 0 j (samplerInitial c w n)

/-- The observation time is polynomial in the single dimension. -/
def sampleWidth (c : Code false) (d n : Nat) : Nat :=
  match samplerTrial c d n ((n+2)^d) with
  | .ret _ (.num z) [] => z.val
  | _ => 0

def SamplerRuns (c : Code false) (d n : Nat) : Prop :=
  let w := Word.width d n 0
  (∀ j, ControlOK (.up c) (samplerTrial c d n j)) ∧
  (n+2)^d * overhead (.up c) ≤ (n+2)^(d+(d+3)) ∧
  ∃ (M : Memory w) (z : Word w),
    samplerTrial c d n ((n+2)^d) = .ret M (.num z) [] ∧
    VM.Scalar.Expanded.execute (Word.ofNat w n) 0 ((n+2)^d * overhead (.up c))
      (.done (samplerInitial c w n)) = .done (.ret M (.num z) []) ∧
    z.val = (Binary.sampleField n).bits

theorem SamplerRuns.width_eq {c : Code false} {d n : Nat} (h : SamplerRuns c d n) :
    sampleWidth c d n = (Binary.sampleField n).bits := by
  obtain ⟨_,_,_,_,e,_,hz⟩ := h
  unfold sampleWidth
  rw [e]
  exact hz

/-- One program works at all dimensions. Its logical word width is
logarithmic in n and independent of the decision parameter k. -/
theorem uniform_sampler :
    ∃ (c : Code false) (d : Nat), staticBound (.up c) ≤ d ∧
      ∀ n : Nat, SamplerRuns c d n ∧
        128*(n+1) ≤ 2^sampleWidth c d n ∧
        2^sampleWidth c d n ≤ (128*(n+1))^2 ∧ sampleWidth c d n ≤ Word.width d n 0 := by
  obtain ⟨c,hc⟩ := sampler_fixed
  obtain ⟨d,hd,space⟩ := VM.budget (.up c) (staticBound (.up c))
  refine ⟨c,d,hd,fun n => ?_⟩
  let w := Word.width d n 0
  obtain ⟨hn,hpow,fit,rate,room⟩ := space n 0 (Nat.zero_le _)
  have en : (Word.ofNat w n).val = n := Word.ofNat_val_of_le _ _ (by unfold w; omega)
  have rep : Heap.Rep (Heap.reset w) (.num (Word.ofNat w n)) (.num n) := by
    have r : Heap.Rep (Heap.reset w) (.num (Word.ofNat w n))
        (.num (Word.ofNat w n).val) := .num _
    rw [en] at r
    exact r
  have h := VM.simulate (Word.ofNat w n) 0 (.up c) fit hpow rep (Heap.reset_fresh w)
    (by rw [en,Fin.val_zero]; change 0 + 2 * _ < 2^w; unfold w; omega) []
  rw [en,Fin.val_zero,Code.run,hc] at h
  obtain ⟨T,y,walk,_,hy⟩ := h
  simp only [time,Nat.pow_zero,Nat.mul_one] at rate
  obtain ⟨M,e,_⟩ := VM.Scalar.drive_ret (walk.finish rate)
  have ok : SamplerRuns c d n := by
    refine ⟨?_,?_,?_⟩
    · intro j
      have hw := VM.staticBound_lt (.up c) hd n 0
      unfold ControlOK samplerTrial samplerInitial
      simp only [VM.Scalar.drive_eq,VM.Scalar.execute_view]
      simp only [VM.Scalar.State.view,
        VM.Scalar.input_view]
      exact ⟨(VM.control ..).1,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hw,
        (VM.control_words _ _ _ _ _ _ hw).2⟩
    · simpa only [time,Nat.pow_zero,Nat.mul_one] using gate_budget hd n 0
    · generalize eh : (Binary.sampleField n).bits = v at hy
      cases hy with
      | num z =>
        refine ⟨M,z,e,?_,rfl⟩
        rw [VM.Scalar.drive_eq] at e
        exact VM.Scalar.Expanded.finish e
  refine ⟨ok,?_⟩
  rw [ok.width_eq,← (Binary.sampleField n).order]
  have bounds := Binary.sample_bounds n
  refine ⟨bounds.1,bounds.2,?_⟩
  have hq : 2^(Binary.sampleField n).bits ≤ (n+2)^20 := by
    rw [← (Binary.sampleField n).order]
    exact Nat.le_trans bounds.2 (Heap.input_scalar_bound n)
  apply Nat.le_of_not_lt
  intro bad
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
  omega

/-- Both programs are chosen before n. Each of the n² independent
tape entries ranges over exactly the alphabet computed by the sampler. -/
theorem sampled_uniform_word_ram :
    ∃ (s : Code false) (e : Nat) (c : Code true) (d : Nat),
      staticBound (.up s) ≤ e ∧ staticBound c ≤ d ∧
      ∀ n : Nat, SamplerRuns s e n ∧
        128*(n+1) ≤ 2^sampleWidth s e n ∧ 2^sampleWidth s e n ≤ (128*(n+1))^2 ∧
      ∀ k : Nat, k ≤ n →
        sampleWidth s e n ≤ Word.width d n k ∧
        (∀ a xs j, PrefixOK c d n k a xs j) ∧
        Runs c d n k ∧
        RAM.Correct (List.range (2^sampleWidth s e n)) (List.range n) k
          (checked n (bit c d n k)) := by
  obtain ⟨s,e,he,sampler⟩ := uniform_sampler
  obtain ⟨c,hc⟩ := fixed
  obtain ⟨d,hd,space⟩ := VM.budget c (staticBound c)
  refine ⟨s,e,c,d,he,hd,fun n => ?_⟩
  obtain ⟨ready,low,high,_⟩ := sampler n
  refine ⟨ready,low,high,fun k hk => ?_⟩
  have ok := run_program hk (hc n k hk) (space n k hk)
  refine ⟨?_,prefix_ok hd n k,ok,?_⟩
  · have room := (space n k hk).2.2.2.2
    have := Heap.input_scalar_bound n
    apply Nat.le_of_not_lt
    intro bad
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    omega
  · rw [ready.width_eq,← (Binary.sampleField n).order,← generate_order]
    exact runs_correct hk ok

end DualColoring.Uniform.Bounded
