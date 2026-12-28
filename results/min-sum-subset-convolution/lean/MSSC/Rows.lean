import Std

/-!
The masked row computation at one fixed split and one fixed right prefix.
The score can include the whole sum over suffix cuts for one output
coefficient. It depends on the actual donor, not on its address.
-/

namespace MSSC.Mask

/-- A binary address, including the unique address at length zero. -/
inductive Addr : Nat → Type where
  | nil : Addr 0
  | cons {n : Nat} (b : Bool) (tail : Addr n) : Addr (n+1)

def addBit : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

def translate : {n : Nat} → Addr n → Addr n → Addr n
  | _, .nil, .nil => .nil
  | _, .cons b u, .cons c v => .cons (addBit b c) (translate u v)

/-- Sum over each address exactly once by branching on its leading bit. -/
def addressSum : (n : Nat) → (Addr n → Int) → Int
  | 0, f => f .nil
  | n+1, f =>
      addressSum n (fun a => f (.cons false a)) +
      addressSum n (fun a => f (.cons true a))

private theorem pairAdd {x y z w : Int} (hx : x = z) (hy : y = w) :
    x + y = z + w := by rw [hx, hy]

theorem addressSum_translate (n : Nat) (eta : Addr n) (f : Addr n → Int) :
    addressSum n (fun a => f (translate eta a)) = addressSum n f := by
  induction n with
  | zero =>
    cases eta
    rfl
  | succ n ih =>
    cases eta with
    | cons b tail =>
      have h₀ := ih tail (fun a => f (.cons false a))
      have h₁ := ih tail (fun a => f (.cons true a))
      cases b
      · exact pairAdd h₀ h₁
      · exact (pairAdd h₁ h₀).trans (Int.add_comm _ _)

private theorem addressSum_sub (n : Nat) (f g : Addr n → Int) :
    addressSum n (fun a => f a - g a) = addressSum n f - addressSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₀ := ih (fun a => f (.cons false a)) (fun a => g (.cons false a))
    have h₁ := ih (fun a => f (.cons true a)) (fun a => g (.cons true a))
    simp only [addressSum]
    rw [h₀, h₁]
    omega

private theorem addressSum_mul (n : Nat) (f : Addr n → Int) (c : Int) :
    addressSum n (fun a => f a * c) = addressSum n f * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [addressSum]
    rw [Int.add_mul]
    exact pairAdd (ih (fun a => f (.cons false a))) (ih (fun a => f (.cons true a)))

variable {σ τ : Type} {n : Nat}

/-- Each coordinate of the mask respects binary addition. -/
def LinearMask (D : Addr n → σ → Bool) : Prop :=
  ∀ (eta a : Addr n) (i : σ), D (translate eta a) i = addBit (D eta i) (D a i)

def shiftBit (x j d : Bool) : Bool := if j then x else addBit d x

/-- Shift only coordinates outside the right prefix. -/
def shift (x j d : σ → Bool) : σ → Bool :=
  fun i => shiftBit (x i) (j i) (d i)

theorem shift_comp (D : Addr n → σ → Bool) (lin : LinearMask D)
    (x j : σ → Bool) (eta a : Addr n) :
    shift (shift x j (D eta)) j (D a) = shift x j (D (translate eta a)) := by
  funext i
  simp only [shift, lin eta a i]
  cases x i <;> cases j i <;> cases D eta i <;> cases D a i <;> rfl

theorem shift_cancel (D : Addr n → σ → Bool) (lin : LinearMask D)
    (x j : σ → Bool) (eta a : Addr n) :
    shift (shift x j (D eta)) j (D (translate eta a)) = shift x j (D a) := by
  funext i
  simp only [shift, lin eta a i]
  cases x i <;> cases j i <;> cases D eta i <;> cases D a i <;> rfl

abbrev Row (σ τ : Type) := (σ → Bool) × (τ → Bool)

/- D₁ includes the map from the global to the local address. -/
variable (D₀ : Addr n → σ → Bool) (D₁ : Addr n → τ → Bool)

/-- Direct donor for the recipient I at address a. -/
def donor (I J : Row σ τ) (a : Addr n) : Row σ τ :=
  (shift I.1 J.1 (D₀ a), shift I.2 J.2 (D₁ a))

/-- The recipient has the shifted outer prefix and the original inner one.
B.1 is the outer representative and B.2 the original inner prefix. -/
def recipient (B J : Row σ τ) (eta : Addr n) : Row σ τ :=
  (shift B.1 J.1 (D₀ eta), B.2)

/-- The shared row uses the representative and the shifted inner prefix. -/
def readRow (B J : Row σ τ) (eta : Addr n) : Row σ τ :=
  (B.1, shift B.2 J.2 (D₁ eta))

theorem masked_row_term (lin₀ : LinearMask D₀) (lin₁ : LinearMask D₁)
    (B J : Row σ τ) (eta a : Addr n) :
    donor D₀ D₁ (readRow D₁ B J eta) J a =
    donor D₀ D₁ (recipient D₀ B J eta) J (translate eta a) := by
  simp only [donor, recipient, readRow, shift_comp D₁ lin₁, shift_cancel D₀ lin₀]

theorem masked_row_reindex (lin₀ : LinearMask D₀) (lin₁ : LinearMask D₁)
    (B J : Row σ τ) (eta : Addr n) (score : Row σ τ → Int) :
    addressSum n (fun a => score (donor D₀ D₁ (readRow D₁ B J eta) J a)) =
    addressSum n (fun a => score (donor D₀ D₁ (recipient D₀ B J eta) J a)) := by
  simp only [masked_row_term D₀ D₁ lin₀ lin₁]
  exact addressSum_translate n eta
    (fun a => score (donor D₀ D₁ (recipient D₀ B J eta) J a))

private theorem shiftBit_fixed (x j d : Bool) :
    shiftBit x j d = x ↔ (j = false → d = false) := by
  cases x <;> cases j <;> cases d <;> decide

theorem shift_fixed (x j d : σ → Bool) :
    shift x j d = x ↔ ∀ i, j i = false → d i = false := by
  constructor
  · intro h i
    exact (shiftBit_fixed (x i) (j i) (d i)).mp (congrFun h i)
  · intro h
    funext i
    exact (shiftBit_fixed (x i) (j i) (d i)).mpr (h i)

/-- The kernel depends on J alone. No injectivity assumption is needed. -/
def inKernel (J : Row σ τ) (a : Addr n) : Prop :=
  (∀ i, J.1 i = false → D₀ a i = false) ∧ (∀ i, J.2 i = false → D₁ a i = false)

theorem stationary_iff_kernel (I J : Row σ τ) (a : Addr n) :
    donor D₀ D₁ I J a = I ↔ inKernel D₀ D₁ J a := by
  constructor
  · intro h
    exact ⟨(shift_fixed _ _ _).mp (congrArg Prod.fst h),
           (shift_fixed _ _ _).mp (congrArg Prod.snd h)⟩
  · intro h
    unfold donor
    rw [(shift_fixed I.1 J.1 (D₀ a)).mpr h.1, (shift_fixed I.2 J.2 (D₁ a)).mpr h.2]

theorem mixed_row_corrected (lin₀ : LinearMask D₀) (lin₁ : LinearMask D₁)
    (B J : Row σ τ) (eta : Addr n) (score : Row σ τ → Int)
    [DecidablePred (inKernel D₀ D₁ J)] :
    addressSum n (fun a => score (donor D₀ D₁ (readRow D₁ B J eta) J a)) -
    addressSum n (fun a => if inKernel D₀ D₁ J a then 0
      else score (donor D₀ D₁ (recipient D₀ B J eta) J a)) =
    addressSum n (fun a => if inKernel D₀ D₁ J a then 1 else 0) *
      score (recipient D₀ B J eta) := by
  rw [masked_row_reindex D₀ D₁ lin₀ lin₁, ← addressSum_sub, ← addressSum_mul]
  apply congrArg (addressSum n)
  funext a
  by_cases h : inKernel D₀ D₁ J a
  · have hfix := (stationary_iff_kernel D₀ D₁ (recipient D₀ B J eta) J a).mpr h
    simp [h, hfix]
  · simp [h]

def zeroAddr : (n : Nat) → Addr n
  | 0 => .nil
  | n+1 => .cons false (zeroAddr n)

theorem zero_translate (n : Nat) :
    translate (zeroAddr n) (zeroAddr n) = zeroAddr n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeroAddr, translate, addBit, ih]

theorem mask_zero (D : Addr n → σ → Bool) (lin : LinearMask D) (i : σ) :
    D (zeroAddr n) i = false := by
  have h := lin (zeroAddr n) (zeroAddr n) i
  rw [zero_translate] at h
  cases hd : D (zeroAddr n) i
  · rfl
  · rw [hd] at h
    contradiction

private theorem sum_bounds (n : Nat) (f : Addr n → Int) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ addressSum n f ∧ f (zeroAddr n) ≤ addressSum n f := by
  induction n with
  | zero => exact ⟨hf .nil, Int.le_refl _⟩
  | succ n ih =>
    have h₀ := ih (fun a => f (.cons false a)) (fun a => hf (.cons false a))
    have h₁ := ih (fun a => f (.cons true a)) (fun a => hf (.cons true a))
    exact ⟨Int.add_nonneg h₀.1 h₁.1, Int.le_trans h₀.2 (Int.le_add_of_nonneg_right h₁.1)⟩

theorem kernel_positive (lin₀ : LinearMask D₀) (lin₁ : LinearMask D₁)
    (J : Row σ τ) [DecidablePred (inKernel D₀ D₁ J)] :
    0 < addressSum n (fun a => if inKernel D₀ D₁ J a then 1 else 0) := by
  have hz : inKernel D₀ D₁ J (zeroAddr n) :=
    ⟨fun i _ => mask_zero D₀ lin₀ i, fun i _ => mask_zero D₁ lin₁ i⟩
  have h := (sum_bounds n (fun a => if inKernel D₀ D₁ J a then 1 else 0)
    (by intro a; split <;> decide)).2
  rw [ite_eq_left hz] at h
  omega

/-- Subtract all moving contributions and divide by the stationary count.
This recovers the direct score even when distinct addresses give the same row. -/
theorem mixed_row_recovered (lin₀ : LinearMask D₀) (lin₁ : LinearMask D₁)
    (B J : Row σ τ) (eta : Addr n) (score : Row σ τ → Int)
    [DecidablePred (inKernel D₀ D₁ J)] :
    (addressSum n (fun a => score (donor D₀ D₁ (readRow D₁ B J eta) J a)) -
     addressSum n (fun a => if inKernel D₀ D₁ J a then 0
       else score (donor D₀ D₁ (recipient D₀ B J eta) J a))) /
    addressSum n (fun a => if inKernel D₀ D₁ J a then 1 else 0) =
      score (recipient D₀ B J eta) := by
  rw [mixed_row_corrected D₀ D₁ lin₀ lin₁]
  exact Int.mul_ediv_cancel_left _ (Int.ne_of_gt (kernel_positive D₀ D₁ lin₀ lin₁ J))

end MSSC.Mask
