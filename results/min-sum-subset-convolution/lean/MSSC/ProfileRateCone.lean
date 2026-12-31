import MSSC.ProfileRateFormula

/-! Costs of a ray of integer masses. A positive entropy may be priced
at an anchor. The resulting upper cost is subadditive and homogeneous
over nonnegative integer combinations. -/

namespace MSSC.Edition2.Profile

inductive Axis where
  | A | B | C | x | y | z | t | lam | eta | count
deriving Repr, DecidableEq

abbrev Ray := Axis → ℕ
def pair (a b : ℕ) (r s : Ray) : Ray := fun i => a * r i + b * s i
def triple (a b c : ℕ) (r s t : Ray) : Ray := pair 1 c (pair a b r s) t

inductive Lin where
  | atAxis (i : Axis)
  | add (u v : Lin)
  | mul (k : ℕ) (u : Lin)
  | zero

namespace Lin
instance : Add Lin := ⟨add⟩
instance : Zero Lin := ⟨zero⟩

def get (r : Ray) : Lin → ℕ
  | .atAxis i => r i
  | .add u v => get r u + get r v
  | .mul k u => k*get r u
  | .zero => 0

theorem get_pair (a b : ℕ) (r s : Ray) (u : Lin) :
    get (pair a b r s) u = a * get r u + b * get s u := by
  induction u with
  | atAxis => rfl
  | add _ _ hu hv => rw [get,hu,hv,get,get]; ring
  | mul _ _ hu => rw [get,hu,get,get]; ring
  | zero => simp [get]

end Lin

inductive Charge where
  | dot (u : Lin) (f : Formula)
  | loss (u v w : Lin)
  | gain (u v w : Lin) (i j k : ℕ)
  | add (f g : Charge)

namespace Charge
instance : Add Charge := ⟨add⟩

/-- Replacing a zero anchor by one unit permits the same proof for
binary and ternary lists. The actual entropy still has a zero component. -/
def price (r : Ray) : Charge → Formula
  | .dot u f => Formula.mul (Lin.get r u) f
  | .loss u v w => - Formula.ent (Lin.get r u) (Lin.get r v) (Lin.get r w)
  | .gain u v w i j k => Formula.major (Lin.get r u) (Lin.get r v) (Lin.get r w)
      (max 1 i) (max 1 j) (max 1 k)
  | .add f g => price r f + price r g

noncomputable def actual (r : Ray) : Charge → ℝ
  | .dot u f => Lin.get r u * f.val
  | .loss u v w => -H (Lin.get r u) (Lin.get r v) (Lin.get r w)
  | .gain u v w _ _ _ => H (Lin.get r u) (Lin.get r v) (Lin.get r w)
  | .add f g => actual r f + actual r g

theorem upper (r : Ray) (f : Charge) : actual r f ≤ (price r f).val := by
  induction f with
  | dot => exact le_rfl
  | loss => simp only [actual,price,Formula.val_neg,Formula.val_ent,le_refl]
  | gain =>
    rw [actual,price,Formula.val_major]
    apply H_le_tangent <;> intros <;> positivity
  | add _ _ a b => exact add_le_add a b

private theorem H_pair {i j k u v w : ℕ} (a b : ℕ) :
    a * H i j k + b * H u v w ≤ H ((a:ℝ)*i+b*u) ((a:ℝ)*j+b*v) ((a:ℝ)*k+b*w) := by
  rw [← H_scale, ← H_scale (b : ℝ)]
  exact H_add (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)

theorem interpolate (a b : ℕ) (r s : Ray) (f : Charge) :
    (price (pair a b r s) f).val ≤ a*(price r f).val + b*(price s f).val := by
  induction f with
  | dot =>
    simp only [price,Lin.get_pair,Formula.val_mul,Nat.cast_add,Nat.cast_mul]
    exact le_of_eq (by ring)
  | loss =>
    simp only [price,Lin.get_pair,Formula.val_neg,Formula.val_ent,Nat.cast_add,Nat.cast_mul,
      mul_neg,← neg_add,neg_le_neg_iff]
    exact H_pair a b
  | gain =>
    simp only [price,Lin.get_pair,Formula.val_major,Nat.cast_add,Nat.cast_mul,tangent]
    exact le_of_eq (by ring)
  | add _ _ hf hg =>
    simp only [price,Formula.val_add]
    linarith only [hf,hg]

end Charge

def Pass (checks : List Charge) (r : Ray) : Prop :=
  ∀ f ∈ checks, (Charge.price r f).val ≤ 0

def Valid (checks : List Charge) (r : Ray) : Prop :=
  ∀ f ∈ checks, Charge.actual r f ≤ 0

def test (checks : List Charge) (r : Ray) : Bool :=
  checks.all fun f => decide ((Charge.price r f).bound true ≤ 0)

theorem pass_of_test {cs : List Charge} {r : Ray} (ok : test cs r) : Pass cs r := by
  intro f hf
  exact Formula.nonpos (of_decide_eq_true (List.all_eq_true.mp ok f hf))

theorem Pass.pair {cs : List Charge} {r s : Ray}
    (hr : Pass cs r) (hs : Pass cs s) (a b : ℕ) : Pass cs (pair a b r s) := by
  intro f hf
  apply (Charge.interpolate a b r s f).trans
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hr f hf))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hs f hf))

theorem Pass.triple {cs : List Charge} {r s t : Ray}
    (hr : Pass cs r) (hs : Pass cs s) (ht : Pass cs t) (a b c : ℕ) :
    Pass cs (triple a b c r s t) :=
  (hr.pair hs a b).pair ht 1 c

theorem Pass.valid {cs : List Charge} {r : Ray} (hr : Pass cs r) : Valid cs r :=
  fun f hf => (Charge.upper r f).trans (hr f hf)

end MSSC.Edition2.Profile
