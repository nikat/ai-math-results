import ClockSpectra.GeneralSameNormalize
import ClockSpectra.GeneralSameMoment
import ClockSpectra.GeneralReflectDefs

/-! Physical form of the same-stripe case and normalized stream actions. -/
namespace ClockSpectra.Same
open Opposite

structure Shape where
  z : Bool
  l : Nat
  m : Nat
  u : Nat
  v : Nat
  deriving DecidableEq, Repr

variable {α : Type}

def pairBlock (P : Table α) (X Y : α) (l m u : Nat) :=
  shifts P Y l ++ P X ++ shifts P Y m ++ P X ++ shifts P Y u

def double (f : Act) (l m u : Int) := T l ⋆ f ⋆ T m ⋆ f ⋆ T u

def Shape.size (b : Shape) : Nat := b.l + b.m + b.u + b.v
def Shape.A (b : Shape) : Int := 2*(b.l : Int) - b.z.toNat
def Shape.B (b : Shape) (r : Bool) : Int := 2*(b.u : Int) + (b.z ^^ r).toNat
def Shape.d (b : Shape) (r : Bool) : Int := (b.m : Int) - b.A - b.B r
def Shape.e (b : Shape) : Int := (b.l : Int) + b.u + b.v
def Shape.sigma (b : Shape) (r : Bool) : Int := b.d r + 3*b.e
def Shape.delta (b : Shape) (r : Bool) : Int := sign b.z (-(b.sigma r))
def Shape.tau (b : Shape) (r : Bool) : Int :=
  if digit (b.d r) then 0 else sign (digit b.l) (2*b.delta r)

def Shape.hit (b : Shape) (r : Bool) : Bool :=
  digit (b.d r) && decide ((b.sigma r).natAbs = 1)

structure Data (P : Table α) (X Y E : α) (s : Bool) (b : Shape) : Prop where
  cover : ∀ i, i = X ∨ i = Y ∨ i = E
  erase : P E = []
  odd : parity (P Y) = true
  nonempty : P X ≠ []
  lower : ∀ x, sweep P (s ^^ x) (P Y) = if x then P Y else []
  upper : ∀ x, sweep P (s ^^ x) (P X) = if x = b.z then
    pairBlock P X Y b.l b.m b.u else shifts P Y b.v

def norm (s : Bool) (p : Mask) : Mask := fun n => s ^^ p n
def op (P : Table α) (s : Bool) (w : List α) : Act :=
  fun p => norm s (action P w (norm s p))

variable {P : Table α} {X Y E : α} {s : Bool} {b : Shape}

@[simp] theorem norm_norm (s : Bool) (p : Mask) : norm s (norm s p) = p := by
  funext n; simp [norm]

@[simp] theorem op_nil (P : Table α) (s : Bool) : op P s [] = id := by
  funext p j; simp [op,norm,action]

theorem op_append (P : Table α) (s : Bool) (v w : List α) :
    op P s (v ++ w) = op P s v ⋆ op P s w := by
  funext p; simp [op,action_append,prod]

theorem op_realizes {w : List α} {m : Mask} (s : Bool) (h : Realizes P w m) :
    XorMode (op P s w) m := by
  intro p
  have he := (stream_iff.mp h).2
  funext j; simp [op,he,norm,add]

theorem op_step (P : Table α) (s : Bool) (w : List α) (x : Bool) (p : Mask) :
    op P s w (prepend x p) = prepend (x ^^ parity w)
      (op P s (sweep P (s ^^ x) w) p) := by
  funext n
  cases n with
  | zero =>
    change (s ^^ ((s ^^ x) ^^ parity w)) = _
    simp [prepend]
  | succ n =>
    simp only [op,norm,action,run_history]
    rfl

theorem Data.lower_op (h : Data P X Y E s b) : op P s (P Y) = T 1 := by
  funext p i
  induction i generalizing p with
  | zero =>
    change (s ^^ ((s ^^ p 0) ^^ parity (P Y))) = _
    simp [h.odd,T,digit]
  | succ i ih =>
    obtain ⟨x,q,rfl⟩ : ∃ x q, p = prepend x q := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    rw [op_step,h.lower,T_step]
    cases x
    · change op P s [] q i = T 0 q i
      rw [op_nil,T_zero]
    · exact ih q

theorem Data.shift_op (h : Data P X Y E s b) (n : Nat) :
    op P s (shifts P Y n) = T n := by
  induction n with
  | zero => simp [shifts]
  | succ n ih =>
    rw [shifts_succ,op_append,h.lower_op,ih,T_add]
    congr 1; omega

theorem Data.upper_op (h : Data P X Y E s b) (x : Bool) (p : Mask) :
    op P s (P X) (prepend x p) = prepend (x ^^ parity (P X))
      ((if x = b.z then double (op P s (P X)) b.l b.m b.u else T b.v) p) := by
  rw [op_step,h.upper]
  split
  · simp only [pairBlock,op_append,h.shift_op,double]
  · rw [h.shift_op]

theorem Shape.gap_parity (b : Shape) (r : Bool) : digit (b.d r) = (digit b.m ^^ r) := by
  unfold digit d A B
  cases r <;> cases b.z <;> by_cases hi : (b.m : Int)%2 = 1 <;> simp [hi] <;> omega

theorem Shape.size_of_hit (b : Shape) {r : Bool} (h : b.hit r = true) : b.size ≤ 2 := by
  have hh := (Bool.and_eq_true_iff.mp h).2
  simp only [sigma,d,A,B,e] at hh
  unfold size
  cases hz : b.z <;> cases r <;> simp [hz] at hh <;> omega

end ClockSpectra.Same
