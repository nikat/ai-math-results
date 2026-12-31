import MSSC.PackRank

/-!
An integral replacement for rational interpolation. At q^i a signed
difference from q^j has leading coefficient one. At every unwanted
node a product of these differences vanishes. Padding by a monomial
puts all desired coordinates at the same order.
-/
namespace MSSC.Pack

variable {α β : Type} {d n : Nat}

theorem accum_map (xs : List α) (f : α → β) (g : β → Int) :
    accum (xs.map f) g = accum xs (fun i => g (f i)) := by
  simp [accum,Function.comp_def]

def times (xs : List α) (f : α → Int) := (xs.map f).prod

theorem times_cons (i : α) (xs : List α) (f : α → Int) :
    times (i::xs) f = f i * times xs f := rfl

theorem times_zero (xs : List α) (f : α → Int) (i : α) (hi : i ∈ xs) (h : f i = 0) :
    times xs f = 0 := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rw [times_cons]
    rcases List.mem_cons.mp hi with rfl | mem
    · rw [h,Int.zero_mul]
    · rw [ih mem,Int.mul_zero]

theorem Leading.times (xs : List α) (d : α → Nat) (f : α → Int → Int)
    (h : ∀ i ∈ xs, Leading (d i) 1 (f i)) :
    Leading (xs.map d).sum 1 (fun q => Pack.times xs (fun i => f i q)) := by
  induction xs with
  | nil => exact Leading.const 1
  | cons a xs ih =>
    have m := (h a (by simp)).mul (ih fun i mem => h i (List.mem_cons_of_mem _ mem))
    simpa only [List.map_cons,List.sum_cons,Int.one_mul,times_cons] using m

def sep (i j : Nat) (q x : Int) :=
  if i = j then 1 else if i < j then x - q^j else q^j - x

def ord (i j : Nat) := if i = j then 0 else min i j

private theorem difference (a b : Nat) (h : a < b) :
    Leading a 1 (fun q => q^a - q^b) := by
  intro q _
  refine ⟨-(q^(b-a-1)), ?_⟩
  have eq : q^b = q^a * (q * q^(b-a-1)) := by
    conv => lhs; rw [show b = a+(1+(b-a-1)) by omega, Int.pow_add, Int.pow_add, Int.pow_one]
  dsimp only
  rw [eq]
  grind

theorem sep_lead (i j : Nat) : Leading (ord i j) 1 (fun q => sep i j q (q^i)) := by
  unfold ord sep
  by_cases h : i = j
  · simp only [h,ite_true]
    exact Leading.const 1
  simp only [ite_eq_right h]
  by_cases h' : i < j
  · simp only [ite_eq_left h', Nat.min_eq_left (Nat.le_of_lt h')]
    exact difference _ _ h'
  · simp only [ite_eq_right h', Nat.min_eq_right (by omega : j ≤ i)]
    exact difference _ _ (by omega)

/-- Coefficients of powers of x in the product of signed factors. -/
def lag (i : Nat) : List Nat → Nat → Int → Int
  | [], r, _ => if r = 0 then 1 else 0
  | j::xs, r, q =>
    let a := lag i xs r q
    let b := if r = 0 then 0 else lag i xs (r-1) q
    if i = j then a else if i < j then b - a*q^j else a*q^j - b

theorem lag_zero (i r : Nat) (xs : List Nat) (q : Int) (h : xs.length < r) :
    lag i xs r q = 0 := by
  induction xs generalizing r with
  | nil => simp [lag,show r ≠ 0 by omega]
  | cons j xs ih =>
    simp only [List.length_cons] at h
    simp [lag, ih r (by omega), ih (r-1) (by omega)]

theorem lag_degree (xs : List Nat) (i r : Nat) (h : ∀ j ∈ xs, j ≤ n) :
    Degree (n*xs.length) (lag i xs r) := by
  induction xs generalizing r with
  | nil => exact Degree.const _ _
  | cons j xs ih =>
    have x := fun k => ih k (fun j m => h j (List.mem_cons_of_mem _ m))
    rw [List.length_cons, Nat.mul_succ]
    have a := (x r).mono (Nat.le_add_right _ n)
    have b : Degree (n * xs.length + n)
        (fun q => if r = 0 then 0 else lag i xs (r-1) q) := by
      by_cases e : r = 0
      · simp only [e,ite_true]; exact Degree.const _ _
      · simp only [ite_eq_right e]
        exact (x _).mono (Nat.le_add_right ..)
    have p := ((x r).shift j).mono (Nat.add_le_add_left (h j (by simp)) (n*xs.length))
    rw [show lag i (j::xs) r = fun q => lag i (j::xs) r q from rfl]
    simp only [lag]
    by_cases e : i = j
    · simpa only [ite_eq_left e] using a
    simp only [ite_eq_right e]
    by_cases e' : i < j
    · simpa only [ite_eq_left e'] using b.sub p
    · simpa only [ite_eq_right e'] using p.sub b

theorem curve_more (k : Nat) (a : Nat → Int) (q : Int) (h : a (k+1) = 0) :
    curve (k+1) a q = curve k a q := by
  unfold curve eval
  rw [List.range_succ, accum_append]
  simp [accum_cons,h]

theorem curve_shift (k : Nat) (a : Nat → Int) (q : Int) :
    curve (k+1) (fun r => if r = 0 then 0 else a (r-1)) q = curve k a q * q := by
  unfold curve eval
  rw [List.range_succ_eq_map, accum_cons, accum_map, ← accum_mul]
  simp [Int.pow_succ, Int.mul_assoc]

theorem curve_sub (k : Nat) (a b : Nat → Int) (q : Int) :
    curve k (fun r => a r - b r) q = curve k a q - curve k b q := by
  unfold curve eval
  have e : ∀ r, (a r - b r) * q^r = a r * q^r + b r * q^r * (-1) := by
    intro; grind
  simp only [id_eq, e, accum_add, accum_mul]
  grind

theorem curve_scale (k : Nat) (a : Nat → Int) (q z : Int) :
    curve k (fun r => a r * z) q = curve k a q * z := by
  unfold curve eval
  rw [← accum_mul]
  apply accum_congr
  intro
  intro
  dsimp only
  ac_rfl

theorem lag_eval (i : Nat) (xs : List Nat) (q x : Int) :
    curve xs.length (fun j => lag i xs j q) x = times xs (fun j => sep i j q x) := by
  induction xs with
  | nil => simp [curve,eval,lag,accum,times]
  | cons j xs ih =>
    rw [List.length_cons, times_cons]
    have p := curve_more xs.length (fun j => lag i xs j q) x (lag_zero i _ xs q (by omega))
    have sh := curve_shift xs.length (fun j => lag i xs j q) x
    rw [sep]
    simp only [lag]
    by_cases h : i = j
    · simp only [ite_eq_left h, Int.one_mul]; exact p.trans ih
    simp only [ite_eq_right h]
    by_cases l : i < j
    · simp only [ite_eq_left l, curve_sub, sh, curve_scale, p, ih]
      grind
    · simp only [ite_eq_right l, curve_sub, sh, curve_scale, p, ih]
      grind

end MSSC.Pack
