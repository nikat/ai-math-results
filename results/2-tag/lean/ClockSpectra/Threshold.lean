import ClockSpectra.Four
import ClockSpectra.Classification

/-! The sharp alphabet threshold and a concrete shortest program. -/
namespace ClockSpectra.Four
open Letter

def signal : Mask := fun i => decide (i % 4 = 0)
def support4 : List Int := [-1,-2,-3,-4]

theorem signal_tail : lights support4 = shift signal := by
  have period (n : Nat) : lights support4 (n + 4) = lights support4 n := by
    have h : iterate (2^2) (lights support4) (n+4) = false := by
      change power 4 (lights support4) (n+4) = false
      rw [power_lights]
      change (iterate 3 pulse (n+4) ^^ (iterate 2 pulse (n+4) ^^
        (iterate 1 pulse (n+4) ^^ (iterate 0 pulse (n+4) ^^ false)))) = false
      rw [(iterate_pulse_last 3).2 _ (by omega), (iterate_pulse_last 2).2 _ (by omega),
          (iterate_pulse_last 1).2 _ (by omega), (iterate_pulse_last 0).2 _ (by omega)]
      rfl
    rw [dyadic_difference] at h
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ h
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 4
    · rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
    rw [period k, ih k (by omega)]
    simp only [shift,signal]
    congr 2 <;> omega

def word25 : List Letter := [D,D,z,z,D,D,z,z,D,D,z,z,D,D,z,z,I,I,I,I,I,I,I,I,e]

theorem word25_correct : word25.length = 25 ∧ Realizes table word25 signal := by
  refine ⟨rfl,realizes_iff.mpr ⟨rfl,?_⟩⟩
  intro x
  have eq : sweep table x word25 = [D,z,D,z,D,z,D,z,I,I,I,I].flatMap table := by
    cases x <;> rfl
  rw [eq,translation_iff]
  exact ⟨rfl,signal_tail⟩

theorem optimal25 : Minimum (ProgramLength table signal) 25 := by
  have eq : prepend true (lights support4) = signal := by
    rw [signal_tail]
    funext n
    cases n <;> rfl
  have h := minimum_length true support4 (by decide)
  rw [eq] at h
  exact h

theorem small_exclusion {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 3) (P : Table (Fin n)) :
    ¬spectrum P signal := by
  intro h
  obtain ⟨_,hc,_⟩ := classification hn hn' P
  have h' := space_stable ((hc signal).mp h) 1
  exact Bool.false_ne_true h'

theorem infinite_spectrum : ∃ f : Nat → Mask,
    (∀ i, spectrum table (f i)) ∧ ∀ i j, f i = f j → i = j := by
  refine ⟨fun i => lights [i],fun i => (spectrum_iff _).mpr (dyadic_lights _),?_⟩
  intro i j he
  have hp := lights_unique (xs := [(i : Int)]) (ys := [(j : Int)]) (by simp) (by simp) he
  have hij := hp.mem_iff.mp (List.mem_singleton_self _)
  simp only [List.mem_singleton] at hij
  omega

end ClockSpectra.Four

namespace ClockSpectra.Four

/-- There is no common upper bound on the eventual periods, even when
each mask may choose its own starting point. -/
theorem unbounded_period (B : Nat) :
    ∃ m, spectrum table m ∧ ∀ d N : Nat, 0 < d → d ≤ B →
      ∃ j, N ≤ j ∧ m (j+d) ≠ m j := by
  let p := 2^B
  have h : B < p := Nat.lt_two_pow_self
  let m : Mask := fun n => decide (n % p = 0)
  refine ⟨m,(spectrum_iff m).mpr ⟨B,0,?_⟩,?_⟩
  · intro j _
    simp [m,p]
  · intro d N hd hB
    refine ⟨N*p,Nat.le_mul_of_pos_right _ (by omega),?_⟩
    simp [m,Nat.add_mod,Nat.mod_eq_of_lt (show d < p by omega),show d ≠ 0 by omega]

end ClockSpectra.Four
