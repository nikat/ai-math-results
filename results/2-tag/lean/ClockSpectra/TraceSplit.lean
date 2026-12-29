import ClockSpectra.TraceSplitDegree
import ClockSpectra.SingletonGcd

/-!
# Recognition of the critical double pair with both stripes split

Write U = u + 2v and V = 2u + v for the two integer scores.
If d = gcd(U,V) divides 3 then the identity lengths include U/d
and V/d, witnessed by repeating one source symbol 3/d times and
padding with the copier. Conversely, d must divide three times every
identity length, so two consecutive lengths force d to divide 3.
-/
namespace ClockSpectra.Trace.SplitDouble

variable {P : Rules}

theorem Pattern.blocks (h : Pattern P) (k a b : Nat)
    (ha : U P*k = 3*a) (hb : V P*k = 3*b) :
    TokenLength P zero a ∧ TokenLength P zero b := by
  have ht := h.extras
  have hu := Nat.mul_le_mul_right k (show 3 ≤ U P by unfold U; omega)
  have hv := Nat.mul_le_mul_right k (show 3 ≤ V P by unfold V; omega)
  have pad (i : Fin 3) (n : Nat) (hn : k ≤ n) :
      (List.replicate k i ++ List.replicate (n-k) 2).length = n := by
    simp
    omega
  constructor
  · have hl := pad 0 a (by omega)
    refine ⟨_,hl,(h.identity_iff _).mpr ?_⟩
    rw [hl]
    simp [List.count_replicate,ha]
  · have hl := pad 1 b (by omega)
    refine ⟨_,hl,(h.identity_iff _).mpr ?_⟩
    rw [hl]
    simp [List.count_replicate,hb]

def divisor (P : Rules) := Nat.gcd (U P) (V P)

theorem Pattern.criterion (h : Pattern P) :
    Singleton.nonzero P ↔ divisor P ∣ 3 := by
  have hu : divisor P ∣ U P := Nat.gcd_dvd_left _ _
  have hv : divisor P ∣ V P := Nat.gcd_dvd_right _ _
  constructor
  · intro hn
    have aux {n} (ht : TokenLength P zero n) : divisor P ∣ 3*n := by
      obtain ⟨w,rfl,hw⟩ := ht
      rw [← (h.identity_iff _).mp hw]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hu _) (Nat.dvd_mul_right_of_dvd hv _)
    obtain ⟨n,h₁,h₂⟩ := (pulse_iff_consecutive P).mp hn.pulse_mem
    have ht := aux h₂
    rw [Nat.mul_succ] at ht
    exact (Nat.dvd_add_iff_right (aux h₁)).mpr ht
  · rintro ⟨k,hk⟩
    apply (nonzero_iff_gcd_one P).mpr
    refine ⟨fun n _ => Nat.one_dvd _,?_⟩
    intro d hd
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    obtain ⟨hx,hy⟩ := h.blocks k a b (by rw [ha,hk]; grind) (by rw [hb,hk]; grind)
    have h₁ : divisor P*d ∣ divisor P :=
      Nat.dvd_gcd (by rw [ha]; exact Nat.mul_dvd_mul_left _ (hd a hx))
        (by rw [hb]; exact Nat.mul_dvd_mul_left _ (hd b hy))
    have hp : 0 < divisor P := by
      by_cases hg : divisor P = 0
      · rw [hg] at hk; simp at hk
      · omega
    exact Nat.dvd_of_mul_dvd_mul_left hp (by rw [Nat.mul_one]; exact h₁)

def classify (P : Rules) : Label := if divisor P ∣ 3 then .II else .I

theorem Pattern.correct (h : Pattern P) : HasClass P (classify P) := by
  unfold classify
  split
  next he =>
    apply Singleton.yes_class (h.criterion.mpr he)
    rintro m n ⟨w,_,hw⟩
    exact h.flat hw
  next he => exact Singleton.no_class (fun hn => he (h.criterion.mp hn))

def recognize (P : Rules) : Option Label :=
  if P 2 = [2] ∧ (P 0).count 0 = 0 ∧ (P 0).count 1 = 2 ∧
      (P 1).count 0 = 2 ∧ (P 1).count 1 = 0 ∧
      (stripe false (P 0)).count 1 = 1 ∧ (stripe false (P 1)).count 0 = 1
  then some (classify P) else none

theorem recognize_sound {P : Rules} {c : Label} (h : recognize P = some c) :
    HasClass P c := by
  unfold recognize at h
  split at h
  next hs =>
    obtain ⟨hc,ha,hx,hy,hb,hl,hr⟩ := hs
    cases h
    exact Pattern.correct ⟨hc,ha,hx,hy,hb,hl,hr⟩
  next => contradiction

end ClockSpectra.Trace.SplitDouble
