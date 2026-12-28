import Std

/-!
# A tower step for finite fields of characteristic two

Given a scalar d outside the image of x ↦ x²+x, adjoin a root θ of
X²+X+d. Elements are coefficient pairs in the basis (1,θ). The next
parameter is dθ, so each subsequent extension uses the same construction.
-/

namespace DualColoring.Binary
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring

structure Parameter (F : Type) [Field F] where
  ct : ∀ x : F, x + x = 0
  d : F
  good : ∀ x : F, x*x+x ≠ d

structure Quad {F : Type} [Field F] (p : Parameter F) where
  lo : F
  hi : F
  deriving DecidableEq

variable {F : Type} [Field F] {p : Parameter F}

namespace Quad

attribute [local instance] Ring.intCast

theorem ext {x y : Quad p} (a : x.lo = y.lo) (b : x.hi = y.hi) : x = y := by
  cases x
  cases y
  simp_all

def lift (x : F) : Quad p := ⟨x, 0⟩

private def plus (x y : Quad p) : Quad p := ⟨x.lo + y.lo, x.hi + y.hi⟩

private def times (x y : Quad p) : Quad p :=
  ⟨x.lo * y.lo + p.d * (x.hi * y.hi),
   x.lo * y.hi + x.hi * y.lo + x.hi * y.hi⟩

private def opposite (x : Quad p) : Quad p := ⟨-x.lo, -x.hi⟩

instance : CommRing (Quad p) where
  add := plus
  mul := times
  neg := opposite
  sub := fun a b => plus a (opposite b)
  natCast := ⟨fun n => lift (OfNat.ofNat n)⟩
  ofNat := fun n => ⟨lift (OfNat.ofNat n)⟩
  intCast := ⟨fun n => lift (Int.cast n)⟩
  nsmul := ⟨fun n a => ⟨n • a.lo, n • a.hi⟩⟩
  zsmul := ⟨fun n a => ⟨n • a.lo, n • a.hi⟩⟩
  npow := ⟨fun a n => Nat.rec (lift 1) (fun _ y => times y a) n⟩
  add_zero a := by
    change plus a (lift 0) = a
    apply ext <;> simp [plus, lift, add_zero]
  add_comm a b := by
    change plus a b = plus b a
    apply ext <;> simp [plus, add_comm]
  add_assoc a b c := by
    change plus (plus a b) c = plus a (plus b c)
    apply ext <;> simp [plus, add_assoc]
  mul_assoc a b c := by
    change times (times a b) c = times a (times b c)
    apply ext <;> simp only [times] <;> grind
  mul_one a := by
    change times a (lift 1) = a
    apply ext <;> simp only [times, lift] <;> grind
  one_mul a := by
    change times (lift 1) a = a
    apply ext <;> simp only [times, lift] <;> grind
  mul_comm a b := by
    change times a b = times b a
    apply ext <;> simp only [times] <;> grind
  left_distrib a b c := by
    change times a (plus b c) = plus (times a b) (times a c)
    apply ext <;> simp only [times, plus] <;> grind
  right_distrib a b c := by
    change times (plus a b) c = plus (times a c) (times b c)
    apply ext <;> simp only [times, plus] <;> grind
  zero_mul a := by
    change times (lift 0) a = lift 0
    apply ext <;> simp only [times, lift] <;> grind
  mul_zero a := by
    change times a (lift 0) = lift 0
    apply ext <;> simp only [times, lift] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change lift (OfNat.ofNat (α := F) (n+1)) = plus (lift (OfNat.ofNat n)) (lift 1)
    exact ext (Semiring.ofNat_succ n) (add_zero (0 : F)).symm
  nsmul_eq_natCast_mul n x := by
    change (⟨n • x.lo, n • x.hi⟩ : Quad p) = times (lift (OfNat.ofNat n)) x
    apply ext <;> simp only [times, lift, Semiring.nsmul_eq_natCast_mul,
      ← Semiring.ofNat_eq_natCast, zero_mul, mul_zero, add_zero]
  neg_add_cancel a := by
    change plus (opposite a) a = lift 0
    exact ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    apply ext
    · exact Ring.neg_zsmul i a.lo
    · exact Ring.neg_zsmul i a.hi
  zsmul_natCast_eq_nsmul i a := by
    apply ext
    · exact Ring.zsmul_natCast_eq_nsmul i a.lo
    · exact Ring.zsmul_natCast_eq_nsmul i a.hi
  intCast_ofNat i := by
    apply ext
    · exact Ring.intCast_ofNat i
    · rfl
  intCast_neg i := by
    apply ext
    · exact Ring.intCast_neg i
    · exact (AddCommGroup.neg_zero (M := F)).symm

@[simp] theorem lo_zero : (0 : Quad p).lo = 0 := rfl
@[simp] theorem hi_zero : (0 : Quad p).hi = 0 := rfl
@[simp] theorem lo_one : (1 : Quad p).lo = 1 := rfl
@[simp] theorem hi_one : (1 : Quad p).hi = 0 := rfl
@[simp] theorem lo_add (x y : Quad p) : (x+y).lo = x.lo + y.lo := rfl
@[simp] theorem hi_add (x y : Quad p) : (x+y).hi = x.hi + y.hi := rfl
@[simp] theorem lo_mul (x y : Quad p) :
    (x*y).lo = x.lo * y.lo + p.d * (x.hi * y.hi) := rfl
@[simp] theorem hi_mul (x y : Quad p) :
    (x*y).hi = x.lo * y.hi + x.hi * y.lo + x.hi * y.hi := rfl

theorem ct (x : Quad p) : x + x = 0 := ext (p.ct _) (p.ct _)

/-- Product with the conjugate, which sends θ to θ+1. -/
def norm (x : Quad p) : F := x.lo * (x.lo + x.hi) + p.d * (x.hi * x.hi)

theorem norm_ne {x : Quad p} (h : x ≠ 0) : norm x ≠ 0 := by
  intro hz
  by_cases hb : x.hi = 0
  · have hsq : x.lo * x.lo = 0 := by
      simpa [norm, hb, mul_zero, add_zero] using hz
    have ha := (Field.of_mul_eq_zero hsq).elim id id
    exact h (ext ha hb)
  · let u := x.lo * x.hi⁻¹
    have hu : u * x.hi = x.lo := by
      unfold u
      rw [mul_assoc, Field.inv_mul_cancel hb, mul_one]
    have vanish : (u * u + u + p.d) * (x.hi * x.hi) = 0 := by
      calc
        _ = u * x.hi * (u * x.hi + x.hi) + p.d * (x.hi * x.hi) := by grind
        _ = norm x := by rw [hu, norm]
        _ = 0 := hz
    have he : u * u + u + p.d = 0 := by
      rcases Field.of_mul_eq_zero vanish with he | he
      · exact he
      · exact False.elim ((Field.of_mul_eq_zero he).elim hb hb)
    apply p.good u
    calc
      _ = u * u + u + (p.d + p.d) := by rw [p.ct, add_zero]
      _ = p.d := by rw [← add_assoc, he, add_comm, add_zero]

/-- Inversion uses one scalar inversion. The same formula sends zero to zero. -/
def recip (x : Quad p) : Quad p :=
  ⟨(x.lo + x.hi) * (norm x)⁻¹, x.hi * (norm x)⁻¹⟩

theorem recip_zero : recip (0 : Quad p) = 0 := by
  apply ext <;> simp [recip, add_zero, zero_mul]

theorem recip_one : recip (1 : Quad p) = 1 := by
  apply ext <;> simp [recip, norm, add_zero, mul_zero, one_mul, zero_mul, Field.inv_one]

theorem mul_recip {x : Quad p} (h : x ≠ 0) : x * recip x = 1 := by
  apply ext
  · calc
      _ = norm x * (norm x)⁻¹ := by
        rw [lo_mul]
        change x.lo * ((x.lo + x.hi) * (norm x)⁻¹) +
          p.d * (x.hi * (x.hi * (norm x)⁻¹)) = _
        rw [← mul_assoc, ← mul_assoc x.hi, ← mul_assoc p.d, ← right_distrib]
        rfl
      _ = 1 := Field.mul_inv_cancel (norm_ne h)
  · rw [hi_mul, hi_one]
    change x.lo * (x.hi * (norm x)⁻¹) + x.hi * ((x.lo + x.hi) * (norm x)⁻¹) +
      x.hi * (x.hi * (norm x)⁻¹) = 0
    generalize (norm x)⁻¹ = s
    calc
      _ = x.hi * ((x.lo + x.hi) * s) + x.hi * ((x.lo + x.hi) * s) := by grind
      _ = 0 := p.ct _

theorem recip_recip (x : Quad p) : recip (recip x) = x := by
  by_cases zero : x = 0
  · rw [zero, recip_zero, recip_zero]
  · have ne : recip x ≠ 0 := by
      intro he
      have h := mul_recip zero
      rw [he, mul_zero] at h
      exact Field.zero_ne_one (congrArg Quad.lo h)
    calc
      _ = 1 * recip (recip x) := (one_mul _).symm
      _ = x * (recip x * recip (recip x)) := by rw [← mul_assoc, mul_recip zero]
      _ = x := by rw [mul_recip ne, mul_one]

private def powInt (x : Quad p) : Int → Quad p
  | .ofNat n => x ^ n
  | .negSucc n => recip (x ^ (n + 1))

private theorem powInt_neg (x : Quad p) (n : Int) : powInt x (-n) = recip (powInt x n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact recip_one.symm
    | succ n => rfl
  | negSucc n => exact (recip_recip (x ^ (n + 1))).symm

instance : Field (Quad p) where
  inv := recip
  div := fun x y => x * recip y
  zpow := ⟨powInt⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := fun h => Field.zero_ne_one (congrArg Quad.lo h)
  inv_zero := recip_zero
  mul_inv_cancel := mul_recip
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := powInt_neg x n

end Quad

/-- In the upper coordinate the map z ↦ z²+z is precisely x ↦ x²+x
on the previous field, so dθ cannot be in its image. -/
def nextParam (p : Parameter F) : Parameter (Quad p) where
  ct := Quad.ct
  d := ⟨0, p.d⟩
  good z h := by
    have he := congrArg Quad.hi h
    have pair : z.lo * z.hi + z.hi * z.lo = 0 := by rw [mul_comm, p.ct]
    simp only [Quad.hi_add, Quad.hi_mul, pair] at he
    rw [add_comm 0, add_zero] at he
    exact p.good z.hi he

end DualColoring.Binary
