import DualColoring.Derivative
import DualColoring.Field

/-!
# Direct coordinate changes in the square-zero tower

Any element of zero constant term can replace one generator. A nonzero
coefficient of that generator suffices for an explicit two-sided inverse.
-/

namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0) (t : Nat)

abbrev Algebra := (tower ct t).carrier
abbrev model := (tower ct t).model
abbrev variableAt := gen (model ct t)
abbrev constant (x : Algebra ct t) := coeff ct t x []
abbrev linear (i : Nat) (x : Algebra ct t) := coeff ct t x [t-1-i]

theorem empty_mask : [] ∈ masks (layout t) := mem_masks.mpr (List.nil_sublist _)

theorem single_mask {i : Nat} (hi : i < t) : [t-1-i] ∈ masks (layout t) := by
  apply mem_masks.mpr
  simp [layout]
  omega

theorem constant_mul (x y : Algebra ct t) :
    constant ct t (x*y) = constant ct t x * constant ct t y :=
  coeff_mul_splits ct t x y (empty_mask t)

theorem constant_scalar (c : F) :
    constant ct t ((model ct t).emb c) = c :=
  coeff_scalar ct t c [] (empty_mask t)

theorem constant_var {i : Nat} (hi : i < t) :
    constant ct t (variableAt ct t i) = 0 :=
  coeff_gen ct t i [] hi (empty_mask t)

theorem linear_mul {i : Nat} (hi : i < t) (x y : Algebra ct t) :
    linear ct t i (x*y) =
      constant ct t x * linear ct t i y + linear ct t i x * constant ct t y :=
  coeff_mul_splits ct t x y (single_mask t hi)

theorem linear_var {i j : Nat} (hi : i < t) (hj : j < t) :
    linear ct t i (variableAt ct t j) = if i = j then 1 else 0 := by
  unfold linear variableAt model
  rw [coeff_gen ct t _ _ hj (single_mask t hi)]
  simp only [List.cons.injEq, and_true, show t-1-i = t-1-j ↔ i = j by omega]

theorem square (x : Algebra ct t) :
    x * x = (model ct t).emb (constant ct t x * constant ct t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let y : Dual (Algebra ct t) := x
    change y * y = lift ((model ct t).emb
      (constant ct t y.lo * constant ct t y.lo))
    apply Dual.ext
    · exact ih _
    · rw [hi_mul, hi_lift, mul_comm y.lo, (model ct t).ct]

theorem square_zero {x : Algebra ct t} (hx : constant ct t x = 0) : x*x=0 := by
  rw [square ct t, hx, zero_mul, (model ct t).zero]

theorem constant_zero {x : Algebra ct t} (hx : x*x = 0) : constant ct t x = 0 := by
  have h := constant_mul ct t x x
  rw [hx, constant, coeff_zero] at h
  exact (Field.of_mul_eq_zero h.symm).elim id id

theorem constant_one {x : Algebra ct t} (hx : x*x = 1) : constant ct t x = 1 := by
  have h : (x+1)*(x+1) = 0 := by
    rw [Circuit.sq_add (model ct t).ct, hx, one_mul, (model ct t).ct]
  have e := constant_zero ct t h
  unfold constant at e
  rw [coeff_add, coeff_one ct t _ (empty_mask t), ite_eq_left rfl] at e
  exact (field_laws ct).add_cancel _ _ 1 (e.trans (ct 1).symm)


/-- Direct substitution, evaluated by one product plus the low slice. -/
def change (i : Nat) (w x : Algebra ct t) : Algebra ct t :=
  part ct t i false x + w * part ct t i true x

structure Move (i : Nat) (w : Algebra ct t) : Prop where
  hom : IsEndo (scalars (model ct t)) (change ct t i w)
  hit : change ct t i w (variableAt ct t i) = w
  miss : ∀ j, j ≠ i → change ct t i w (variableAt ct t j) = variableAt ct t j

theorem move {i : Nat} (hi : i < t) {w : Algebra ct t} (hw : w*w=0) :
    Move ct t i w := by
  let A := tower ct t
  have iok : i < A.model.e.length := by rw [A.rank]; exact hi
  let es := A.model.e.modify i (fun _ => w)
  have sq : Sq es := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    unfold es
    rw [List.getElem_modify]
    split
    · exact hw
    · exact A.model.sq _ (List.getElem_mem _)
  let φ := A.free.extend (embedding A.model) es (List.length_modify _ _ _) sq
  have hit : φ.run (variableAt ct t i) = w := by
    rw [Extension.at_index]
    simp [es, List.getElem?_eq_getElem iok]
  have miss (j : Nat) (h : j ≠ i) :
      φ.run (variableAt ct t j) = variableAt ct t j := by
    rw [Extension.at_index]
    simp [es, Ne.symm h]
    rfl
  have eq : change ct t i w = φ.run := by
    funext x
    rw [single_update ct t i φ.isEndo miss x, hit]
    rfl
  constructor
  · rw [eq]
    exact φ.isEndo
  · rw [eq, hit]
  · rw [eq]
    exact miss

theorem decomp (i : Nat) (x : Algebra ct t) :
    x = part ct t i false x + variableAt ct t i * part ct t i true x :=
  single_update ct t i (IsEndo.id _) (fun _ _ => rfl) x

theorem part_free (i : Nat) (b : Bool) (x : Algebra ct t) :
    part ct t i false (part ct t i b x) = part ct t i b x := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    cases i with
    | zero => rfl
    | succ i =>
      apply Dual.ext <;> exact ih _ _

theorem Move.fixed {i : Nat} {w : Algebra ct t} (h : Move ct t i w)
    (b : Bool) (x : Algebra ct t) :
    change ct t i w (part ct t i b x) = part ct t i b x := by
  let P := (tower ct t).free.presentation
  have eq : change ct t i w ∘ P.erase i = P.erase i := by
    apply P.ext_endo (h.hom.comp (P.erase_end i)) (P.erase_end i)
    intro j
    rw [Function.comp_apply]
    by_cases he : j = i
    · subst j
      rw [P.erase_hit, h.hom.zero]
    · rw [Presentation.erase, P.miss _ _ _ he]
      exact h.miss j he
  have e := congrFun eq (part ct t i b x)
  simp only [Function.comp_apply, P, single_erase, part_free] at e
  exact e

theorem constant_part {i : Nat} (hi : i < t) (x : Algebra ct t) :
    constant ct t (part ct t i false x) = constant ct t x ∧
    constant ct t (part ct t i true x) = linear ct t i x := by
  simp [constant, linear, coeff_part ct t _ _ _ _ hi, coeff_setBit]


def scaleInv (i : Nat) (w : Algebra ct t) :=
  (model ct t).emb (linear ct t i w * linear ct t i w)⁻¹

def inverse (i : Nat) (w : Algebra ct t) :=
  (variableAt ct t i + part ct t i false w) * part ct t i true w * scaleInv ct t i w

theorem invMove {i : Nat} (hi : i < t) {w : Algebra ct t} (hw : w*w=0) :
    Move ct t i (inverse ct t i w) := by
  apply move ct t hi
  apply square_zero
  rw [inverse, constant_mul, constant_mul]
  have eq : constant ct t (variableAt ct t i + part ct t i false w) = 0 := by
    rw [constant, coeff_add]
    change constant ct t (variableAt ct t i) + constant ct t (part ct t i false w) = 0
    rw [constant_var ct t hi, (constant_part ct t hi _).1,
      constant_zero ct t hw, add_zero]
  rw [eq, zero_mul, zero_mul]

theorem invCancel {i : Nat} (hi : i < t) {w : Algebra ct t}
    (hb : linear ct t i w ≠ 0) (u : Algebra ct t) :
    u * part ct t i true w * part ct t i true w * scaleInv ct t i w = u := by
  have h : linear ct t i w * linear ct t i w ≠ 0 :=
    fun e => (Field.of_mul_eq_zero e).elim hb hb
  rw [mul_assoc u, square, (constant_part ct t hi w).2, scaleInv, mul_assoc,
    ← (model ct t).mul, Field.mul_inv_cancel h, (model ct t).one, mul_one]

theorem backHit {i : Nat} (hi : i < t) {w : Algebra ct t} (_hw : w*w=0)
    (hb : linear ct t i w ≠ 0) :
    change ct t i (inverse ct t i w) w = variableAt ct t i := by
  rw [change, inverse]
  let u := variableAt ct t i + part ct t i false w
  have e := invCancel ct t hi hb u
  rw [mul_assoc (u * _), mul_comm (part ct t i true w) (scaleInv ct t i w),
    ← mul_assoc] at e
  rw [e]
  unfold u
  rw [add_comm _ (variableAt ct t i + _), add_assoc, (model ct t).ct, add_zero]

theorem forwardHit {i : Nat} (hi : i < t) {w : Algebra ct t} (hw : w*w=0)
    (hb : linear ct t i w ≠ 0) :
    change ct t i w (inverse ct t i w) = variableAt ct t i := by
  have h := move ct t hi hw
  have eq : w + part ct t i false w = variableAt ct t i * part ct t i true w := by
    conv => lhs; lhs; rw [decomp ct t i w]
    rw [add_comm (part ct t i false w), add_assoc, (model ct t).ct, add_zero]
  rw [inverse, h.hom.mul, h.hom.mul, h.hom.add, h.hit, Move.fixed _ _ h,
    Move.fixed _ _ h, h.hom.fixed (scaleInv ct t i w) ⟨_,rfl⟩, eq, invCancel ct t hi hb]

theorem inverse_laws {i : Nat} (hi : i < t) {w : Algebra ct t} (hw : w*w=0)
    (hb : linear ct t i w ≠ 0) :
    change ct t i (inverse ct t i w) ∘ change ct t i w = id ∧
    change ct t i w ∘ change ct t i (inverse ct t i w) = id := by
  let P := (tower ct t).free.presentation
  have f := move ct t hi hw
  have g := invMove ct t hi hw
  constructor
  · apply P.ext_endo (g.hom.comp f.hom) (IsEndo.id _)
    intro j
    change change ct t i (inverse ct t i w) (change ct t i w (variableAt ct t j)) =
      variableAt ct t j
    by_cases h : j=i
    · subst j
      rw [f.hit, backHit ct t hi hw hb]
    · rw [f.miss j h, g.miss j h]
  · apply P.ext_endo (f.hom.comp g.hom) (IsEndo.id _)
    intro j
    change change ct t i w (change ct t i (inverse ct t i w) (variableAt ct t j)) =
      variableAt ct t j
    by_cases h : j=i
    · subst j
      rw [g.hit, forwardHit ct t hi hw hb]
    · rw [g.miss j h, f.miss j h]

end DualColoring.Direct
