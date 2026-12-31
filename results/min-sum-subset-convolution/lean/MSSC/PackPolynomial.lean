import Std

/-!
Integer polynomial certificates. The leading-term predicate records a
congruence at all positive integers. Its error can be an arbitrary integer
function. A polynomial on the other side of the equality still has the
specified coefficient, without any field operations or division by a scale.
-/
namespace MSSC.Pack

variable {α β : Type}

/-- Finite sums with multiplicity, including zero-length sums. -/
def accum (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem accum_nil (f : α → Int) : accum [] f = 0 := rfl

theorem accum_cons (a : α) (xs : List α) (f : α → Int) :
    accum (a :: xs) f = f a + accum xs f := rfl

theorem accum_append (xs ys : List α) (f : α → Int) :
    accum (xs ++ ys) f = accum xs f + accum ys f := by
  simp [accum]

theorem accum_congr {xs : List α} {f g : α → Int}
    (h : ∀ a ∈ xs, f a = g a) : accum xs f = accum xs g := by
  exact congrArg List.sum (List.map_congr_left h)

@[simp] theorem accum_zero (xs : List α) : accum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [accum_cons, ih, Int.add_zero]

theorem accum_add (xs : List α) (f g : α → Int) :
    accum xs (fun a => f a + g a) = accum xs f + accum xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [accum_cons, ih, accum_cons, accum_cons]; omega

theorem accum_mul (xs : List α) (f : α → Int) (t : Int) :
    accum xs (fun a => f a * t) = accum xs f * t := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [accum_cons, ih, accum_cons, Int.add_mul]

theorem mul_accum (xs : List α) (t : Int) (f : α → Int) :
    accum xs (fun a => t * f a) = t * accum xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [accum_cons, ih, accum_cons, Int.mul_add]

theorem accum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    accum xs (fun a => accum ys (f a)) =
    accum ys (fun b => accum xs (fun a => f a b)) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [accum_cons, ih, accum_add]

def cross (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem cross_cons (x : α) (xs : List α) (ys : List β) :
    cross (x::xs) ys = ys.map (fun y => (x,y)) ++ cross xs ys := rfl

@[simp] theorem cross_length (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih => simp [cross_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem accum_product (xs : List α) (ys : List β) (f : α → β → Int) :
    accum (cross xs ys) (fun p => f p.1 p.2) = accum xs (fun a => accum ys (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [cross_cons, accum_append, ih, accum_cons]
    simp [accum, Function.comp_def]

theorem accum_pairs (xs : List α) (ys : List β) (f : α → Int) (g : β → Int) :
    accum (cross xs ys) (fun p => f p.1 * g p.2) = accum xs f * accum ys g := by
  rw [accum_product xs ys (fun x y => f x * g y)]
  simp only [mul_accum, accum_mul]

/-- The term at order k is t and earlier orders are zero. -/
def Leading (k : Nat) (t : Int) (f : Int → Int) : Prop :=
  ∀ q : Int, 0 < q → ∃ e : Int, f q = q^k * (t + q * e)

variable {f g : Int → Int} {m k : Nat} {s t : Int}

theorem Leading.const (s : Int) : Leading 0 s (fun _ => s) := by
  intro q _
  exact ⟨0, by simp⟩

theorem Leading.mono (k : Nat) (s : Int) : Leading k s (fun q => s * q^k) := by
  intro q _
  exact ⟨0, by simp [Int.mul_comm]⟩

theorem Leading.add (u : Leading m s f) (v : Leading m t g) :
    Leading m (s+t) (fun q => f q + g q) := by
  intro q hq
  obtain ⟨a, ha⟩ := u q hq
  obtain ⟨b, hb⟩ := v q hq
  exact ⟨a+b, by dsimp; rw [ha,hb]; grind⟩

theorem Leading.mul (u : Leading m s f) (v : Leading k t g) :
    Leading (m+k) (s*t) (fun q => f q * g q) := by
  intro q hq
  obtain ⟨a, ha⟩ := u q hq
  obtain ⟨b, hb⟩ := v q hq
  exact ⟨s*b+a*t+q*a*b, by dsimp; rw [ha,hb, Int.pow_add]; grind⟩

def eval (xs : List α) (d : α → Nat) (a : α → Int) (q : Int) :=
  accum xs (fun i => a i * q^(d i))

def coeff (xs : List α) (d : α → Nat) (a : α → Int) (k : Nat) :=
  accum xs (fun i => if d i = k then a i else 0)

def lower (a : α → Int) (d : α → Nat) (i : α) :=
  if d i = 0 then 0 else a i

def dropDeg (d : α → Nat) (i : α) := d i - 1

theorem eval_split (xs : List α) (d : α → Nat) (a : α → Int) (q : Int) :
    eval xs d a q = coeff xs d a 0 + q * eval xs (dropDeg d) (lower a d) q := by
  unfold eval coeff
  rw [← mul_accum, ← accum_add]
  apply accum_congr
  intro i _
  unfold dropDeg lower
  by_cases h : d i = 0
  · simp [h]
  · simp only [ite_eq_right h]
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ d i by omega), Int.pow_succ]
    grind

theorem coeff_succ (xs : List α) (d : α → Nat) (a : α → Int) (k : Nat) :
    coeff xs d a (k+1) = coeff xs (dropDeg d) (lower a d) k := by
  apply accum_congr
  intro i _
  unfold dropDeg lower
  grind

theorem all_dvd_zero (z : Int) (h : ∀ q : Int, 0 < q → q ∣ z) : z = 0 := by
  have hd := (Int.natAbs_dvd_natAbs).mpr (h (↑(z.natAbs + 1)) (by omega))
  simp only [Int.natAbs_natCast] at hd
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem coeff_zero {xs : List α} {d : α → Nat} {a : α → Int}
    (h : Leading 0 t (eval xs d a)) : coeff xs d a 0 = t := by
  have eq : coeff xs d a 0 - t = 0 := by
    apply all_dvd_zero
    intro q hq
    obtain ⟨e,he⟩ := h q hq
    rw [eval_split, Int.pow_zero, Int.one_mul] at he
    exact ⟨e - eval xs (dropDeg d) (lower a d) q, by rw [Int.mul_sub]; omega⟩
  omega

theorem extract {xs : List α} {d : α → Nat} {a : α → Int}
    (h : Leading k t (eval xs d a)) : coeff xs d a k = t := by
  induction k generalizing d a with
  | zero => exact coeff_zero h
  | succ k ih =>
    have lo : coeff xs d a 0 = 0 := by
      apply coeff_zero
      intro q hq
      obtain ⟨e,he⟩ := h q hq
      exact ⟨q^k * (t+q*e), by rw [he, Int.pow_succ]; grind⟩
    rw [coeff_succ]
    apply ih
    intro q hq
    obtain ⟨e,he⟩ := h q hq
    rw [eval_split,lo,Int.zero_add,Int.pow_succ,Int.mul_comm (q^k),Int.mul_assoc] at he
    exact ⟨e, Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0) he⟩

end MSSC.Pack
