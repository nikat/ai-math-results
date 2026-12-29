import ClockSpectra.TraceParity
import ClockSpectra.SingletonGcd

/-! Four singleton second stripes. The identity statistic divides by
two at every section of a balanced word. -/
namespace ClockSpectra.Trace.Four
variable {P : Rules} {w : Word}
structure Uniform (P : Rules) : Prop extends Pattern P where
  split : (stripe false (P 1)).count 0 = 2
  first : row P false = 1
  second : row P true = 1
  positive : 3 < extraB P + 4*extraA P

def A (P : Rules) := extraA P + extraB P
def B (P : Rules) := 4*extraA P + extraB P
def score (P : Rules) (w : Word) := A P*w.count 0 + B P*w.count 1
def Balanced (P : Rules) (w : Word) :=
  ∀ x : Bool, 2*(subword P w x).count 1 = w.count 0

theorem Uniform.upper (h : Uniform P) (w : Word) (x : Bool) :
    (subword P w x).count 0 = 2*w.count 1 := by
  have hr := h.split
  have hs : StripeLaw P equal := by
    rcases shapes h.toPattern with ⟨_,_⟩|⟨_,hs|hs⟩
    · omega
    · have he := hs 1 false
      unfold concentrated at he
      omega
    · exact hs
  exact product_law hs (by unfold Additive equal; constructor <;> intros <;> omega) w x

theorem Uniform.exact (h : Uniform P) (i : Fin 3) (x y : Bool) :
    visits P (P i) x y = [i].count 1 := by
  have he := visit_sum h.toPattern i x
  have ht := Binary.count_stripe 0 (P i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [h.aa] at ht
    change _ = 0
    cases x <;> cases y <;> omega
  · rw [h.ba] at ht
    have hf := h.first
    have hg := h.second
    have hh := h.split
    unfold row at hf hg
    change _ = 1
    cases x <;> cases y <;> omega
  · rw [h.copy] at ht he ⊢
    change _ + _ = 0 at ht
    change _ = 0
    cases x <;> cases y <;> omega

theorem Uniform.bal (h : Uniform P) (w : Word) (x : Bool) :
    Balanced P (subword P w x) := by
  have he (y : Bool) : visits P (w.flatMap P) x y = w.count 1 := by
    induction w generalizing x y with
    | nil => rfl
    | cons i w ih =>
      rw [List.flatMap_cons,visit_add,h.exact,ih,List.count_cons,List.count_cons,List.count_nil]
      omega
  intro y
  rw [h.upper]
  unfold visits at he
  rw [sweep_stripe] at he
  exact congrArg (2*·) (he y)

theorem Uniform.equation (h : Uniform P) (hb : Balanced P w) (x : Bool) :
    2*score P (subword P w x) + 3*w.length = score P w + 3*degree P w := by
  have he := hb x
  unfold score A B degree
  rw [h.upper,Nat.mul_add,Nat.mul_left_comm 2 (4*extraA P+extraB P),he]
  grind only

theorem Uniform.value (h : Uniform P) (hb : Balanced P w) (hw : Good P w) :
    score P w = 3*w.length := by
  have all (n : Nat) : ∀ u, Balanced P u → Good P u →
      (2 : Int)^n ∣ (score P u : Int) - 3*u.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u hu hv
      have hf := ih _ (h.bal u false) (hv.step false)
      have he := h.equation hu false
      have hg := hv.len h.toPattern false
      rw [Int.pow_succ,Int.mul_comm]
      rw [show (score P u : Int)-3*u.length =
        2*((score P (subword P u false) : Int)-3*(subword P u false).length) by omega]
      exact Int.mul_dvd_mul_left _ hf
  let N := ((score P w : Int) - 3*w.length).natAbs
  have ht := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (all N w hb hw)
    (by rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self)
  omega

end ClockSpectra.Trace.Four
