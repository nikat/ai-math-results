import DualColoring.BoundedWalk
import DualColoring.BoundedPolynomial
import DualColoring.BoundedInput
import DualColoring.BoundedTheorem

/-!
# A common exponent for the machine resources

The word width is chosen once for the entire program. Its static operands,
the input image, the heap allocated during execution and the transition
count all fit. A caller may impose an additional fixed lower bound on the
exponent, for example to accommodate the read-only program table.
-/
namespace DualColoring.Uniform.Bounded.VM

private def Sufficient (P : ∀ w : Nat, Word w → Prop) :=
  ∃ d : Nat, ∀ (w : Nat) (n : Word w), (n.val+2)^d < 2^w → P w n

private theorem Sufficient.and {P Q : ∀ w : Nat, Word w → Prop}
    (hp : Sufficient P) (hq : Sufficient Q) :
    Sufficient (fun w n => P w n ∧ Q w n) := by
  obtain ⟨a,hp⟩ := hp
  obtain ⟨b,hq⟩ := hq
  refine ⟨max a b,fun w n h => ⟨hp w n ?_, hq w n ?_⟩⟩
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)) h
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)) h

private theorem sufficient {b : Bool} (c : Code b) :
    Sufficient (fun _ n => Fits n c) := by
  induction c with
  | arg => exact ⟨0,fun _ _ _ => trivial⟩
  | lit i =>
    refine ⟨i,fun w n h => ?_⟩
    exact Nat.lt_trans Nat.lt_two_pow_self
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) h)
  | bound d => exact ⟨d,fun _ _ h => h⟩
  | «calc» _ _ _ _ hx hy hz => exact hx.and (hy.and hz)
  | up _ hx => exact hx
  | use _ _ hx hf => exact hx.and hf
  | save _ _ hx hf => exact hx.and hf
  | build _ _ _ hx hf => exact hx.and hf
  | map _ _ _ hx hf => exact hx.and hf
  | fold _ _ _ _ hx hz hf => exact hx.and (hz.and hf)
  | dense _ _ hx hf => exact hx.and hf

theorem budget (c : Code true) (floor : Nat) :
    ∃ d : Nat, floor ≤ d ∧ ∀ n k : Nat, k ≤ n →
      let w := Word.width d n k
      n < 2^w ∧ 2^k < 2^w ∧ Fits (Word.ofNat w n) c ∧
      c.rate n k ≤ time d n k ∧ (n+2)^20 + 2*c.rate n k < 2^w := by
  obtain ⟨a,fit⟩ := sufficient c
  obtain ⟨b,run⟩ := c.polynomial
  let e := max floor (max 20 (max a b))
  refine ⟨e+2,by unfold e; omega,fun n k hk => ?_⟩
  let w := Word.width (e+2) n k
  have pos : 0 < n+2 := by omega
  have base : ∀ i ≤ e, (n+2)^i ≤ time e n k := by
    intro i hi
    exact Nat.le_trans (Nat.pow_le_pow_right pos hi)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))
  have input := base 20 (by unfold e; omega)
  have size := base a (by unfold e; omega)
  have hn : n ≤ time e n k := by
    have h := base 1 (by unfold e; omega)
    rw [Nat.pow_one] at h
    omega
  have hpow : 2^k ≤ time e n k :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)
  have hr : c.rate n k ≤ time e n k :=
    Nat.le_trans (run n k hk)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (show b ≤ e by unfold e; omega)))
  have grow : time e n k * 4 ≤ time (e+2) n k := by
    unfold time
    rw [Nat.pow_add,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2))
  have hw : time (e+2) n k < 2^w := by
    have h : time (e+2) n k ≤ 2^w - 1 := Word.width_bound _ _ _
    have := Nat.two_pow_pos w
    omega
  change n < 2^w ∧ 2^k < 2^w ∧ Fits (Word.ofNat w n) c ∧
      c.rate n k ≤ time (e+2) n k ∧ (n+2)^20 + 2*c.rate n k < 2^w
  refine ⟨by omega,by omega,fit w _ ?_,by omega,by omega⟩
  rw [Word.ofNat_val_of_le _ _ (by omega)]
  omega

end DualColoring.Uniform.Bounded.VM
