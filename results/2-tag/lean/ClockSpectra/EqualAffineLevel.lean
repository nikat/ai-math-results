import ClockSpectra.EqualAffineCodes

/-! At the first exceptional level, the error in the second row
changes the numerator of its slope by half the modulus. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

def num (P : Rules) := D P + 2 * delta P
def half (n : Nat) : Int := 2^(n+2)

theorem half_ne (n : Nat) : half n ≠ 0 := Int.pow_ne_zero (by decide)
theorem half_four (n : Nat) : half n = 4 * (2:Int)^n := by
  unfold half;rw [Int.pow_succ,Int.pow_succ];grind

theorem odd_mul {x y : Int} (hx : x%2 = 1) (hy : y%2 = 1) : x*y%2 = 1 := by
  rw [Int.mul_emod,hx,hy];rfl

theorem odd_power {x : Int} (hx : x%2 = 1) (n : Nat) : x^n%2 = 1 := by
  induction n with
  | zero => rw [Int.pow_zero];decide
  | succ n ih => rw [Int.pow_succ];exact odd_mul ih hx

structure Level (P : Rules) (n : Nat) : Prop extends Layout P where
  den : D P % 2 = 1
  diff : delta P % 2 = 1
  first : ∃ k : Int, err P = 2^(n+1)*(1+2*k)

variable {P : Rules} {n : Nat}

theorem Level.odd (h : Level P n) : num P % 2 = 1 := by
  have := h.den; unfold num;omega

theorem Level.error (h : Level P n) : ∃ k : Int, 2*delta P*err P = half n*(1+2*k) := by
  obtain ⟨k,hk⟩ := h.first
  have he : delta P = 1+2*(delta P/2) := by have := h.diff;omega
  refine ⟨delta P/2+delta P*k,?_⟩
  unfold half
  rw [Int.pow_succ,hk];grind

theorem Level.initial (h : Level P n) (r : Bool) :
    Affine (act P (letter r)) (num P) (D P) (intercept P (delta P) (D P) r) (n+2) := by
  obtain ⟨k,hk⟩ := h.error
  exact h.approx (g := delta P) rfl _ ⟨_,hk⟩ r

def changeBit (P : Rules) (r : Bool) : Int := if r then (bit P true false).toNat else 0

private theorem adjust (h : Level P n) (r c : Bool) (p : Mask) :
    ∃ k : Int, (if r && c then 2*delta P*err P else 0) =
      half n * (r.toNat * code false (prepend (bit P r c) p) (n+3) +
        changeBit P r) + 2^(n+3)*k := by
  obtain ⟨k,hk⟩ := h.error
  rw [code_pre,Int.pow_succ,← show half n = (2:Int)^(n+2) from rfl]
  cases r
  · exact ⟨0,by simp [changeBit]⟩
  · cases c
    · refine ⟨-((bit P true false).toNat:Int)-code false p (n+2),?_⟩
      simp [changeBit];grind
    · refine ⟨k-code false p (n+2),?_⟩
      rw [h.flip]
      cases e : bit P true false <;> simp [changeBit,e] <;> grind

theorem Level.final (h : Level P n) (r : Bool) :
    Affine (act P (letter r)) (num P + half n * r.toNat) (D P)
      (intercept P (delta P) (D P) r + half n * changeBit P r) (n+3) := by
  intro p
  obtain ⟨x,q,rfl⟩ := split_input p
  obtain ⟨c,rfl⟩ := h.either r x
  obtain ⟨k,hk⟩ := h.next (g := delta P) (d := D P) rfl r c q (h.initial c)
  obtain ⟨l,hl⟩ := adjust h r c q
  refine ⟨k+l,?_⟩
  unfold num
  grind

def AtLevel (n : Nat) (f : Act) (a d : Int) :=
  ∀ p q, ∃ k : Int,
    d * (code false (f p) (n+3) - code false (f q) (n+3)) =
      a * (code false p (n+3) - code false q (n+3)) + half n*2*k

theorem at_level {f : Act} {a d b : Int} (he : Affine f a d b (n+3)) : AtLevel n f a d := by
  intro p q
  obtain ⟨x,hx⟩ := he p
  obtain ⟨y,hy⟩ := he q
  rw [Int.pow_succ] at hx hy
  exact ⟨x-y,by unfold half;grind⟩

theorem AtLevel.pre {f g : Act} {a b c d : Int}
    (hf : AtLevel n f a b) (hg : AtLevel n g c d) :
    AtLevel n (fun p => g (f p)) (a*c) (b*d) := by
  intro p q
  obtain ⟨x,hx⟩ := hf p q
  obtain ⟨y,hy⟩ := hg (f p) (f q)
  exact ⟨c*x+b*y,by grind⟩

theorem AtLevel.adjust {f : Act} {a b c : Int}
    (hf : AtLevel n f a b) (he : ∃ x : Int, a = c + half n*2*x) :
    AtLevel n f c b := by
  intro p q
  obtain ⟨x,hx⟩ := hf p q
  obtain ⟨y,hy⟩ := he
  exact ⟨x+y*(code false p (n+3)-code false q (n+3)),by grind⟩

theorem Level.product (h : Level P n) (w : W) :
    AtLevel n (op P true (w.flatMap P)) ((num P)^arity w + half n * (w.count 2 : Int))
      ((D P)^arity w) := by
  induction w with
  | nil =>
    rw [List.flatMap_nil,op_nil,show arity [] = 0 from rfl]
    exact fun p q => ⟨0,by simp⟩
  | cons i w ih =>
    rw [List.flatMap_cons,op_append]
    have ha : arity (i::w) = arity [i] + arity w := arity_cat [i] w
    rw [ha]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · have he := (at_level (n := n) (copier h.copy _)).pre ih
      rw [Int.one_mul,Int.one_mul] at he
      simp [show arity [0] = 0 from rfl]; exact he
    · have he := (at_level (h.final false)).pre ih
      rw [show arity [1] = 1 from rfl,Nat.add_comm,Int.pow_succ,Int.pow_succ,
        Int.mul_comm _ (D P)]
      apply he.adjust
      have hv : num P = 1+2*(num P/2) := by have := h.odd;omega
      refine ⟨num P/2 * (w.count 2:Int),?_⟩
      simp;grind
    · have he := (at_level (h.final true)).pre ih
      rw [show arity [2] = 1 from rfl,Nat.add_comm,Int.pow_succ,Int.pow_succ,
        Int.mul_comm _ (D P)]
      apply he.adjust
      have hv : num P = 1+2*(num P/2) := by have := h.odd;omega
      have ht : (num P)^arity w = 1+2*((num P)^arity w/2) := by
        have := odd_power h.odd (arity w);omega
      have hm := half_four n
      refine ⟨(num P/2+2*2^n) * (w.count 2:Int) + (num P)^arity w/2,?_⟩
      simp;grind

end ClockSpectra.EqualAffine
