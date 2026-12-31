import DualColoring.Tower
import DualColoring.Convolution

/-!
# Coefficient tables of the square-zero tower

At rank zero the table contains the scalar. At every later rank the first
half omits the new generator and the second half contains it. Thus the
first generator of the model is the most significant mask bit.
-/

namespace DualColoring.Square
open Lean.Grind

variable {F : Type} [CommSemiring F] (ct : ∀ x : F, x + x = 0)

/-- Flatten recursively, lower block before upper block. -/
def encode : (t : Nat) → (tower ct t).carrier → List F
  | 0, x => [x]
  | t+1, x =>
    let u : Dual (tower ct t).carrier := x
    encode t u.lo ++ encode t u.hi

/-- A total decoder. The inverse law on lists uses the exact length. -/
def decode : (t : Nat) → List F → (tower ct t).carrier
  | 0, xs => xs.headD 0
  | t+1, xs =>
    (⟨decode t (xs.take (2^t)), decode t (xs.drop (2^t))⟩ : Dual (tower ct t).carrier)

theorem encode_length (t : Nat) (x : (tower ct t).carrier) :
    (encode ct t x).length = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [encode, List.length_append, ih, Nat.pow_succ, Nat.mul_two]

theorem decode_encode (t : Nat) (x : (tower ct t).carrier) :
    decode ct t (encode ct t x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    have h := encode_length ct t u.lo
    have lo := List.take_left (l₁ := encode ct t u.lo) (l₂ := encode ct t u.hi)
    have hi := List.drop_left (l₁ := encode ct t u.lo) (l₂ := encode ct t u.hi)
    rw [h] at lo hi
    change (⟨decode ct t ((encode ct t u.lo ++ encode ct t u.hi).take (2^t)),
      decode ct t ((encode ct t u.lo ++ encode ct t u.hi).drop (2^t))⟩ :
        Dual (tower ct t).carrier) = u
    rw [lo, hi, ih, ih]
    rfl

theorem encode_decode (t : Nat) (xs : List F) (len : xs.length = 2^t) :
    encode ct t (decode ct t xs) = xs := by
  induction t generalizing xs with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    rfl
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_two] at len
    change encode ct t (decode ct t (xs.take (2^t))) ++
      encode ct t (decode ct t (xs.drop (2^t))) = xs
    rw [ih _ (by rw [List.length_take]; omega), ih _ (by rw [List.length_drop]; omega)]
    exact List.take_append_drop _ _

abbrev Table (F : Type) (t : Nat) := { xs : List F // xs.length = 2^t }

def toTable (t : Nat) (x : (tower ct t).carrier) : Table F t :=
  ⟨encode ct t x, encode_length ct t x⟩

def ofTable (t : Nat) (xs : Table F t) : (tower ct t).carrier :=
  decode ct t xs.val

theorem ofTable_toTable (t : Nat) (x : (tower ct t).carrier) :
    ofTable ct t (toTable ct t x) = x := decode_encode ct t x

theorem toTable_ofTable (t : Nat) (xs : Table F t) :
    toTable ct t (ofTable ct t xs) = xs := Subtype.ext (encode_decode ct t xs.val xs.property)

theorem encode_top (t : Nat) (x : (tower ct t).carrier) :
    (encode ct t x).getLast? = some ((tower ct t).model.top x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    change (encode ct t u.lo ++ encode ct t u.hi).getLast? = some ((tower ct t).model.top u.hi)
    rw [List.getLast?_append, ih]
    rfl

theorem encode_add (t : Nat) (x y : (tower ct t).carrier) :
    encode ct t (x + y) = List.zipWith (· + ·) (encode ct t x) (encode ct t y) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    let v : Dual (tower ct t).carrier := y
    change encode ct t (u.lo + v.lo) ++ encode ct t (u.hi + v.hi) =
      List.zipWith (· + ·) (encode ct t u.lo ++ encode ct t u.hi)
        (encode ct t v.lo ++ encode ct t v.hi)
    rw [ih, ih, List.zipWith_append (by rw [encode_length, encode_length])]

open Convolution

/-- The newest bit is numbered t at rank t+1. -/
def layout (t : Nat) : Mask := (List.range t).reverse

theorem layout_succ (t : Nat) : layout (t+1) = t :: layout t := by
  simp [layout, List.range_succ]

theorem layout_nodup (t : Nat) : (layout t).Nodup :=
  (List.reverse_perm _).symm.nodup List.nodup_range

theorem bit_absent {t : Nat} {s : Mask} (h : s ∈ masks (layout t)) : t ∉ s := by
  intro hm
  have hh := mask_subset h hm
  simp [layout] at hh

/-- Read the coefficient specified by a mask. Higher bits are ignored. -/
def coeff : (t : Nat) → (tower ct t).carrier → Mask → F
  | 0, x, _ => x
  | t+1, x, s =>
    let u : Dual (tower ct t).carrier := x
    if t ∈ s then coeff t u.hi s else coeff t u.lo s

theorem coeff_old (t : Nat) (x : (tower ct t).carrier) (s : Mask)
    (j : Nat) (hj : t ≤ j) : coeff ct t x (j :: s) = coeff ct t x s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ne : t ≠ j := by omega
    simp only [coeff, List.mem_cons, ne, false_or, ih _ (by omega)]

theorem coeff_low (t : Nat) (u : Dual (tower ct t).carrier) {s : Mask} (h : t ∉ s) :
    coeff ct (t+1) u s = coeff ct t u.lo s := by
  simp only [coeff, h, ↓reduceIte]

theorem coeff_high (t : Nat) (u : Dual (tower ct t).carrier) (s : Mask) :
    coeff ct (t+1) u (t :: s) = coeff ct t u.hi s := by
  simp only [coeff, List.mem_cons_self, ↓reduceIte]
  exact coeff_old ct t u.hi s t (Nat.le_refl _)

theorem coeff_add (t : Nat) (x y : (tower ct t).carrier) (s : Mask) :
    coeff ct t (x + y) s = coeff ct t x s + coeff ct t y s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    let v : Dual (tower ct t).carrier := y
    by_cases h : t ∈ s
    · simp only [coeff, h, ↓reduceIte]
      exact ih u.hi v.hi
    · erw [coeff_low ct t (u + v) h, coeff_low ct t u h, coeff_low ct t v h]
      exact ih u.lo v.lo

theorem encode_coeff (t : Nat) (x : (tower ct t).carrier) :
    encode ct t x = (masks (layout t)).map (coeff ct t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    change encode ct t u.lo ++ encode ct t u.hi = _
    rw [ih, ih, layout_succ, masks, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left (fun _ h => (coeff_low ct t u (bit_absent h)).symm)
    · exact List.map_congr_left (fun s _ => (coeff_high ct t u s).symm)

private theorem splits_congr {s : Mask} {f g : Mask → Mask → F}
    (h : ∀ a b, a ⊆ s → b ⊆ s → f a b = g a b) : splits s f = splits s g := by
  induction s generalizing f g with
  | nil => exact h [] [] (List.Subset.refl _) (List.Subset.refl _)
  | cons i s ih =>
    rw [splits, splits]
    congr 1
    · exact ih (fun a b ha hb =>
        h a (i :: b) (List.subset_cons_of_subset _ ha) (List.cons_subset_cons i hb))
    · exact ih (fun a b ha hb =>
        h (i :: a) b (List.cons_subset_cons i ha) (List.subset_cons_of_subset _ hb))

theorem coeff_mul_splits (t : Nat) (x y : (tower ct t).carrier)
    {s : Mask} (hs : s ∈ masks (layout t)) :
    coeff ct t (x * y) s = splits s (fun a b => coeff ct t x a * coeff ct t y b) := by
  induction t generalizing s with
  | zero =>
    have eq : s = [] := by simpa [layout, masks] using hs
    subst s
    rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    let v : Dual (tower ct t).carrier := y
    rw [layout_succ, masks, List.mem_append] at hs
    rcases hs with h | h
    · erw [coeff_low ct t (u * v) (bit_absent h), lo_mul, ih _ _ h]
      apply splits_congr
      intro a b ha hb
      rw [coeff_low ct t u (fun ht => bit_absent h (ha ht)),
          coeff_low ct t v (fun ht => bit_absent h (hb ht))]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      erw [coeff_high ct t (u * v), hi_mul, coeff_add, ih _ _ hr, ih _ _ hr, splits]
      congr 1
      · apply splits_congr
        intro a b ha _
        rw [coeff_low ct t u (fun ht => bit_absent hr (ha ht)), coeff_high ct t v]
      · apply splits_congr
        intro a b _ hb
        rw [coeff_low ct t v (fun ht => bit_absent hr (hb ht)), coeff_high ct t u]

/-- Multiplication in the recursive tower is exactly the ranked coefficient
algorithm at every mask. The transform identity is stated by finite sums. -/
theorem coeff_mul_ranked (t : Nat) (x y : (tower ct t).carrier)
    {s : Mask} (hs : s ∈ masks (layout t)) :
    coeff ct t (x * y) s = ranked (coeff ct t x) (coeff ct t y) s := by
  have nd := (layout_nodup t).sublist (mem_masks.mp hs)
  rw [coeff_mul_splits ct t x y hs, splits_eq nd, ranked_eq_convolution ct _ _ _ nd]
  rfl

theorem encode_mul_ranked (t : Nat) (x y : (tower ct t).carrier) :
    encode ct t (x * y) =
      (masks (layout t)).map (ranked (coeff ct t x) (coeff ct t y)) := by
  rw [encode_coeff]
  exact List.map_congr_left (fun _ h => coeff_mul_ranked ct t x y h)

end DualColoring.Square
