import DualColoring.ProductRAM
import DualColoring.Derivative
import DualColoring.Move

/-!
# Updating dense coefficient banks

The two slices of a polynomial and the shift by a generator are register
renamings. Linear updates need only scalar work per mask. A nonlinear stage
uses one ranked product. The future multipliers are computed in a batch and
retained across the recursive call.
-/

namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring Convolution Square

variable {Ω F : Type} [CommSemiring F] {ct : ∀ a : F, a+a=0} {t i : Nat}
    {A : Mem Ω F} {x y : Ω → (tower ct t).carrier}

theorem Stored.constant (A : Mem Ω F) (a : (tower ct t).carrier) :
    Stored ct t A (fun _ => a) := fun _ _ => Has.lit A _

theorem Stored.slice (hx : Stored ct t A x) (hi : i < t) (b : Bool) :
    Stored ct t A (fun w => part ct t i b (x w)) := by
  intro s hs
  simp only [coeff_part ct t _ _ _ _ hi]
  by_cases h : t-1-i ∈ s
  · simp only [if_pos h]
    exact Has.lit _ _
  · simp only [if_neg h]
    apply hx
    split
    · exact mem_setBit _ _ _
    · exact hs

theorem Stored.shift (hx : Stored ct t A x) (hi : i < t) :
    Stored ct t A (fun w => gen (tower ct t).model i * x w) := by
  intro s hs
  simp only [gen_coeff_mul ct t i _ s hi hs]
  by_cases h : t-1-i ∈ s
  · simp only [if_pos h]
    exact hx _ (mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs)))
  · simp only [if_neg h]
    exact Has.lit _ _

private theorem scale_coeff (ct : ∀ a : F, a+a=0) (t : Nat) (c : F)
    (z : (tower ct t).carrier) (s : Mask) :
    coeff ct t ((tower ct t).model.emb c * z) s = c * coeff ct t z s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := z
    change coeff ct (t+1) ((⟨(tower ct t).model.emb c, 0⟩ : Dual _) * u) s =
      c * coeff ct (t+1) u s
    simp only [coeff, lo_mul, hi_mul, zero_mul, add_zero]
    split <;> apply ih

theorem Stored.scale {c : Ω → F} (hx : Stored ct t A x) (hc : A.Has c) :
    Build A (2^t) (fun B => Stored ct t B (fun w => (tower ct t).model.emb (c w) * x w)) := by
  have p := Build.batch (masks (layout t)) 1
    (fun s (B : Mem Ω F) => B.Has (fun w => c w * coeff ct t (x w) s))
    (fun _ {_ _} e h => h.mono e) (fun s hs => Build.mul hc (hx _ hs))
  simpa only [Stored, scale_coeff, masks_length, layout, List.length_reverse,
    List.length_range, Nat.mul_one] using p

def stageCost (t : Nat) := 8 * (t+1)^2 * 2^t + 2^t

theorem Stored.stage (hy : Stored ct t A y) (hx : Stored ct t A x) (hi : i < t) :
    Build A (stageCost t) (fun B => Stored ct t B (fun w =>
      (tower ct t).free.presentation.stage i (y w) (x w))) := by
  simp only [single_stage]
  apply ((hy.shift hi).mul (hx.slice hi true)).bind
  intro B e h
  exact ((hx.slice hi false).mono e).add h

theorem Stored.factor {is : List Nat} {b : Ω → Nat → (tower ct t).carrier}
    (hx : Stored ct t A x) (small : ∀ j ∈ is, j < t)
    (hb : ∀ j ∈ is, Stored ct t A (fun w => b w j)) :
    Build A (is.length^2 * stageCost t) (fun B => Stored ct t B
      (fun w => (tower ct t).free.presentation.factor is (b w) (x w))) := by
  induction is generalizing A b with
  | nil =>
    simp only [List.length_nil, Nat.zero_pow (by decide : 0 < 2), Nat.zero_mul,
      Substitution.Presentation.factor_nil, id_eq]
    exact Build.pure hx
  | cons j js ih =>
    have hj := small j List.mem_cons_self
    have h := hb j List.mem_cons_self
    let P := (tower ct t).free.presentation
    let d := fun w => P.stage j (b w j) ∘ b w
    have p := Build.batch js (stageCost t)
      (fun k (B : Mem Ω F) => Stored ct t B (fun w => d w k))
      (fun _ {_ _} e r => r.mono e)
      (fun k hk => h.stage (hb k (List.mem_cons_of_mem _ hk)) hj)
    simp only [Substitution.Presentation.factor_cons, Function.comp_apply]
    have cost : js.length * stageCost t + (js.length^2 * stageCost t + stageCost t) ≤
        (j::js).length^2 * stageCost t := by rw [List.length_cons]; grind
    refine Build.weaken (p.bind ?_) cost
    intro B e ready
    refine (ih (b := d) (hx.mono e) (fun k hk => small k (List.mem_cons_of_mem _ hk))
      ready).bind ?_
    intro C g out
    exact ((h.mono e).mono g).stage out hj

end DualColoring.RAM
