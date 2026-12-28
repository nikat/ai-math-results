import DualColoring.Coordinate

/-!
# One more square-zero coordinate

The two coefficient blocks store the monomials without and with the new
generator. A product with two copies of this generator vanishes. The top
coordinate after extension is the old top coordinate on the second block.
-/

namespace DualColoring.Square

open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Projection

structure Dual (R : Type) where
  lo : R
  hi : R
  deriving DecidableEq

theorem Dual.ext {R : Type} {u v : Dual R} (lo : u.lo = v.lo) (hi : u.hi = v.hi) :
    u = v := by
  cases u
  cases v
  simp_all

variable {R : Type} [CommSemiring R]

def lift (x : R) : Dual R := ⟨x, 0⟩

def eps (R : Type) [CommSemiring R] : Dual R := ⟨0, 1⟩

private def pairAdd (x y : Dual R) : Dual R := ⟨x.lo + y.lo, x.hi + y.hi⟩

private def pairMul (x y : Dual R) : Dual R :=
  ⟨x.lo * y.lo, x.lo * y.hi + x.hi * y.lo⟩

instance : CommSemiring (Dual R) where
  add := pairAdd
  mul := pairMul
  natCast := ⟨fun n => lift (OfNat.ofNat n)⟩
  ofNat := fun n => ⟨lift (OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => pairMul (lift (OfNat.ofNat n)) a⟩
  npow := ⟨fun a n => Nat.rec (lift 1) (fun _ y => pairMul y a) n⟩
  add_zero a := by
    change pairAdd a (lift 0) = a
    apply Dual.ext <;> simp [pairAdd, lift, add_zero]
  add_comm a b := by
    change pairAdd a b = pairAdd b a
    apply Dual.ext <;> simp [pairAdd, add_comm]
  add_assoc a b c := by
    change pairAdd (pairAdd a b) c = pairAdd a (pairAdd b c)
    apply Dual.ext <;> simp [pairAdd, add_assoc]
  mul_assoc a b c := by
    change pairMul (pairMul a b) c = pairMul a (pairMul b c)
    apply Dual.ext <;> simp only [pairMul] <;> grind
  mul_one a := by
    change pairMul a (lift 1) = a
    apply Dual.ext <;> simp only [pairMul, lift] <;> grind
  left_distrib a b c := by
    change pairMul a (pairAdd b c) = pairAdd (pairMul a b) (pairMul a c)
    apply Dual.ext <;> simp only [pairMul, pairAdd] <;> grind
  zero_mul a := by
    change pairMul (lift 0) a = lift 0
    apply Dual.ext <;> simp only [pairMul, lift] <;> grind
  mul_comm a b := by
    change pairMul a b = pairMul b a
    apply Dual.ext <;> simp only [pairMul] <;> grind
  one_mul a := by
    change pairMul (lift 1) a = a
    apply Dual.ext <;> simp only [pairMul, lift] <;> grind
  right_distrib a b c := by
    change pairMul (pairAdd a b) c = pairAdd (pairMul a c) (pairMul b c)
    apply Dual.ext <;> simp only [pairMul, pairAdd] <;> grind
  mul_zero a := by
    change pairMul a (lift 0) = lift 0
    apply Dual.ext <;> simp only [pairMul, lift] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change lift (OfNat.ofNat (α := R) (n+1)) = pairAdd (lift (OfNat.ofNat n)) (lift 1)
    exact Dual.ext (Semiring.ofNat_succ n) (add_zero (0 : R)).symm

@[simp] theorem lo_zero : (0 : Dual R).lo = 0 := rfl
@[simp] theorem hi_zero : (0 : Dual R).hi = 0 := rfl
@[simp] theorem lo_one : (1 : Dual R).lo = 1 := rfl
@[simp] theorem hi_one : (1 : Dual R).hi = 0 := rfl
@[simp] theorem lo_add (x y : Dual R) : (x + y).lo = x.lo + y.lo := rfl
@[simp] theorem hi_add (x y : Dual R) : (x + y).hi = x.hi + y.hi := rfl
@[simp] theorem lo_mul (x y : Dual R) : (x * y).lo = x.lo * y.lo := rfl
@[simp] theorem hi_mul (x y : Dual R) : (x * y).hi = x.lo * y.hi + x.hi * y.lo := rfl
@[simp] theorem lo_lift (x : R) : (lift x).lo = x := rfl
@[simp] theorem hi_lift (x : R) : (lift x).hi = 0 := rfl
@[simp] theorem lo_eps : (eps R).lo = 0 := rfl
@[simp] theorem hi_eps : (eps R).hi = 1 := rfl

theorem lift_zero : lift (0 : R) = 0 := rfl
theorem lift_one : lift (1 : R) = 1 := rfl

theorem lift_mul (x y : R) : lift (x * y) = lift x * lift y := by
  apply Dual.ext <;> simp [zero_mul, mul_zero, add_zero]

theorem lift_add (x y : R) : lift (x + y) = lift x + lift y := by
  apply Dual.ext <;> simp [add_zero]

theorem eps_sq : eps R * eps R = 0 := by
  apply Dual.ext <;> simp [zero_mul, mul_zero, add_zero]

theorem decompose (u : Dual R) : u = lift u.lo + eps R * lift u.hi := by
  apply Dual.ext <;> simp [zero_mul, add_zero, one_mul] <;> grind

theorem dual_ct (ct : ∀ x : R, x + x = 0) (a : Dual R) : a + a = 0 :=
  Dual.ext (ct _) (ct _)

theorem vol_lift (xs : List R) : vol (xs.map lift) = lift (vol xs) := by
  induction xs with
  | nil => exact lift_one.symm
  | cons x xs ih =>
    change lift x * vol (xs.map lift) = lift (x * vol xs)
    rw [ih, lift_mul]

/-- The lower block either vanishes or still uses exactly as many generators. -/
private theorem vol_lo (es : List R) (xs : List (Dual R))
    (sub : ∀ x ∈ xs, x ∈ eps R :: es.map lift) :
    (vol xs).lo = 0 ∨ ∃ ys, ys ⊆ es ∧ ys.length = xs.length ∧ (vol xs).lo = vol ys := by
  induction xs with
  | nil => exact .inr ⟨[], List.nil_subset _, rfl, rfl⟩
  | cons x xs ih =>
    change (x * vol xs).lo = 0 ∨ _
    rcases List.mem_cons.mp (sub x (by simp)) with rfl | h
    · exact .inl (zero_mul _)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    rcases ih (fun y hy => sub y (List.mem_cons_of_mem _ hy)) with eq | ⟨ys, hs, he, eq⟩
    · exact .inl (by rw [lo_mul, eq, mul_zero])
    refine .inr ⟨z :: ys, List.cons_subset.mpr ⟨hz, hs⟩, by simp [he], ?_⟩
    change z * (vol xs).lo = z * vol ys
    rw [eq]

/-- A nonzero upper block uses exactly one fewer generator. The argument
allows repeated input generators and requires no assumption that zero
divisors in the coefficient algebra are absent. -/
private theorem vol_hi (es : List R) (xs : List (Dual R))
    (sub : ∀ x ∈ xs, x ∈ eps R :: es.map lift) :
    (vol xs).hi = 0 ∨ ∃ ys, ys ⊆ es ∧ ys.length + 1 = xs.length ∧ (vol xs).hi = vol ys := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, y ∈ eps R :: es.map lift :=
      fun y hy => sub y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp (sub x (by simp)) with rfl | h
    · have hit : (vol (eps R :: xs)).hi = (vol xs).lo := by
        change 0 * (vol xs).hi + 1 * (vol xs).lo = _
        grind
      rw [hit]
      rcases vol_lo es xs tail with hz | ⟨ys,hs,he,eq⟩
      · exact .inl hz
      exact .inr ⟨ys,hs, by simp [he], eq⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have hit : (vol (lift z :: xs)).hi = z * (vol xs).hi := by
      change z * (vol xs).hi + 0 * (vol xs).lo = _
      rw [zero_mul, add_zero]
    rw [hit]
    rcases ih tail with eq | ⟨ys,hs,he,eq⟩
    · exact .inl (by rw [eq, mul_zero])
    exact .inr ⟨z :: ys, List.cons_subset.mpr ⟨hz,hs⟩, by simp [he], congrArg (z * ·) eq⟩

variable {F : Type} [CommSemiring F]

/-- Adjoin a new first generator, keeping the order of the remaining ones. -/
def grow (M : Model F R) : Model F (Dual R) where
  emb c := lift (M.emb c)
  zero := by rw [M.zero, lift_zero]
  one := by rw [M.one, lift_one]
  add x y := by rw [M.add, lift_add]
  mul x y := by rw [M.mul, lift_mul]
  ct := dual_ct M.ct
  e := eps R :: M.e.map lift
  sq := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact eps_sq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    rw [← lift_mul, M.sq z hz, lift_zero]
  top u := M.top u.hi
  top_zero := M.top_zero
  top_add u v := M.top_add u.hi v.hi
  full c := by
    change M.top (lift (M.emb c) * (eps R * vol (M.e.map lift))).hi = c
    rw [vol_lift]
    simp [zero_mul, add_zero, one_mul]
    rw [add_comm (0 : R), add_zero, M.full]
  short c xs sub lt := by
    change M.top (lift (M.emb c) * vol xs).hi = 0
    simp only [hi_mul, hi_lift, lo_lift, zero_mul, add_zero]
    rcases vol_hi M.e xs sub with eq | ⟨ys,hs,he,eq⟩
    · rw [eq, mul_zero, M.top_zero]
    rw [eq]
    simp only [List.length_cons, List.length_map] at lt
    exact M.short c ys (fun x hx => hs hx) (by omega)

end DualColoring.Square
