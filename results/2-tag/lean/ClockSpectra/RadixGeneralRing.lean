import Std

/-! Integer pairs representing a + b√2 and odd-power cancellation. -/
namespace ClockSpectra.RadixGeneral
@[ext] structure D where
  a : Int
  b : Int
  deriving DecidableEq

instance : Zero D := ⟨⟨0,0⟩⟩
instance : OfNat D 1 := ⟨⟨1,0⟩⟩
instance : Add D := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub D := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Neg D := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Mul D := ⟨fun x y => ⟨x.a*y.a + 2*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩

def pi : D := ⟨0,1⟩

@[simp] theorem a_zero : (0 : D).a = 0 := rfl
@[simp] theorem b_zero : (0 : D).b = 0 := rfl
@[simp] theorem a_one : (1 : D).a = 1 := rfl
@[simp] theorem b_one : (1 : D).b = 0 := rfl
@[simp] theorem a_pi : pi.a = 0 := rfl
@[simp] theorem b_pi : pi.b = 1 := rfl
@[simp] theorem a_add (x y : D) : (x+y).a = x.a+y.a := rfl
@[simp] theorem b_add (x y : D) : (x+y).b = x.b+y.b := rfl
@[simp] theorem a_sub (x y : D) : (x-y).a = x.a-y.a := rfl
@[simp] theorem b_sub (x y : D) : (x-y).b = x.b-y.b := rfl
@[simp] theorem a_neg (x : D) : (-x).a = -x.a := rfl
@[simp] theorem b_neg (x : D) : (-x).b = -x.b := rfl
@[simp] theorem a_mul (x y : D) : (x*y).a = x.a*y.a+2*x.b*y.b := by rfl
@[simp] theorem b_mul (x y : D) : (x*y).b = x.a*y.b+x.b*y.a := by rfl

macro "dsolve" : tactic => `(tactic| (apply D.ext <;> (try simp) <;> grind))

def odd (x : D) := x.a % 2 = 1
def power (x : D) : Nat → D
  | 0 => 1
  | n+1 => x * power x n

theorem power_add (x : D) (m n : Nat) :
    power x (m+n) = power x m * power x n := by
  induction m with
  | zero => rw [Nat.zero_add,power];dsolve
  | succ m ih => rw [Nat.succ_add,power,power,ih];dsolve

theorem power_odd {x : D} (hx : odd x) (n : Nat) : odd (power x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold odd at *
    rw [power,a_mul,Int.add_emod,Int.mul_emod x.a,hx,ih]
    rw [Int.mul_assoc 2]; omega

theorem zero_norm (u v : Int) (h : u*u = 2*v*v) : u = 0 ∧ v = 0 := by
  rw [Int.mul_assoc] at h
  by_cases hn : u = 0
  · subst u
    have : v*v = 0 := by omega
    exact ⟨rfl,(Int.mul_eq_zero.mp this).elim id id⟩
  have hu : u % 2 = 0 := by
    have e := Int.mul_emod u u 2
    rcases (show u%2=0 ∨ u%2=1 by omega) with h'|h'
    · exact h'
    · rw [h'] at e; omega
  have e' : v*v = 2*(u/2)*(u/2) := by grind
  have hh : v.natAbs < u.natAbs := by
    have he := congrArg Int.natAbs h
    simp only [Int.natAbs_mul] at he
    have he' : u.natAbs*u.natAbs = 2*(v.natAbs*v.natAbs) := he
    apply Nat.lt_of_not_ge
    intro no
    have := Nat.mul_le_mul no no
    have : v.natAbs * v.natAbs ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)

    omega
  have := zero_norm v (u/2) e'
  omega
termination_by u.natAbs

theorem cancel {x y : D} (h : x*y = 0) : x=0 ∨ y=0 := by
  have a := congrArg D.a h
  have b := congrArg D.b h
  simp at a b
  by_cases e : x.a*x.a = 2*x.b*x.b
  · exact .inl (D.ext (zero_norm _ _ e).1 (zero_norm _ _ e).2)
  right
  have hh : x.a*x.a - 2*x.b*x.b ≠ 0 := by omega
  apply D.ext
  · exact (Int.mul_eq_zero.mp (show (x.a*x.a-2*x.b*x.b)*y.a=0 by grind)).resolve_left hh
  · exact (Int.mul_eq_zero.mp (show (x.a*x.a-2*x.b*x.b)*y.b=0 by grind)).resolve_left hh

theorem factor {x y : D} (hx : odd x) (hy : odd y) (n : Nat) :
    ∃ t : D, power x n - power y n = (x-y)*t ∧ t.a%2=(n:Int)%2 := by
  induction n with
  | zero => exact ⟨0,by rw [power,power];dsolve,rfl⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨x*t+power y n,?_,?_⟩
    · have a := congrArg D.a ht
      have b := congrArg D.b ht
      simp at a b
      rw [power,power]
      dsolve
    · have hp := power_odd hy n
      unfold odd at *
      rw [a_add,a_mul,Int.mul_assoc 2]
      have hm := Int.mul_emod x.a t.a 2
      rw [hx,Int.one_mul] at hm
      omega

theorem odd_exponent {x y : D} (hx : odd x) (hy : odd y) (n : Nat) (hn : n%2=1)
    (h : power x n = power y n) : x=y := by
  obtain ⟨t,he,ht⟩ := factor hx hy n
  rw [h] at he
  have hh : (x-y)*t=0 := by rw [←he];dsolve
  have ht' : t ≠ 0 := fun h => by rw [h,a_zero] at ht; omega
  have f := (cancel hh).resolve_right ht'
  have a := congrArg D.a f
  have b := congrArg D.b f
  simp at a b
  dsolve

theorem negpow (y : D) (n : Nat) : power (-y) n =
    if n%2=0 then power y n else -(power y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,power,ih]
    split <;> split <;> first | omega | dsolve

theorem root {x y : D} (hx : odd x) (hy : odd y) (n : Nat) (hn : 0 < n)
    (h : power x n = power y n ∨ power x n = -(power y n)) :
    x=y ∨ x = -y := by
  by_cases he : n%2=1
  · rcases h with h|h
    · exact .inl (odd_exponent hx hy n he h)
    · have hy' : odd (-y) := by unfold odd at *;rw [a_neg];omega
      exact .inr (odd_exponent hx hy' n he (by rw [negpow,he];exact h))
  have e : n = n/2+n/2 := by omega
  rw [e,power_add,power_add] at h
  have step (p q : D) (hp : odd p) (hh : p*p=q*q ∨ p*p= -(q*q)) :
      p=q ∨ p = -q := by
    rcases hh with hh|hh
    · have a := congrArg D.a hh
      have b := congrArg D.b hh
      simp at a b
      have hz : (p-q)*(p+q)=0 := by dsolve
      rcases cancel hz with hz|hz
      · left
        have a' := congrArg D.a hz
        have b' := congrArg D.b hz
        simp at a' b'; dsolve
      · right
        have a' := congrArg D.a hz
        have b' := congrArg D.b hz
        simp at a' b'; dsolve
    · have a := congrArg D.a hh
      simp only [a_mul,a_neg,Int.mul_assoc] at a
      have nn (z : Int) : 0 ≤ z*z := by
        by_cases h : 0 ≤ z
        · exact Int.mul_nonneg h h
        · simpa [Int.neg_mul_neg] using (Int.mul_nonneg (a := -z) (b := -z) (by omega) (by omega))
      have hp0 := nn p.a
      have hp1 : p.a*p.a ≠ 0 := by rw [Ne,Int.mul_eq_zero];unfold odd at hp;omega
      have := nn q.a
      have := nn q.b
      have := nn p.b
      omega
  exact root hx hy (n/2) (by omega) (step _ _ (power_odd hx _) h)
termination_by n

end ClockSpectra.RadixGeneral

