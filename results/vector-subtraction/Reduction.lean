import Game

/-!
Theorem 12 of S. H. Chakrawar (Hexagon 2611.01142v1), specialized to
a=2, D=2, X₀=p. Reproved for our Int-based SG recursion in Lean + Std.
Cf. ThreeMove.reduceD in lean/src/ThreeReduceD.lean of the author's repository.
-/
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem swap_mex (a b c : Nat) : mex a b c = mex b a c := by
  simp only [mex,Bool.and_eq_true,bne_iff_ne]
  (repeat' split) <;> omega

theorem sg_swap (b x y : Int) (hb : 5 ≤ b) : sg b x y = sg b y x := by
  generalize eq : (x+y+1).toNat = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    rw [sg.eq_1 b x y,sg.eq_1 b y x]
    by_cases p : x < 0 ∨ y < 0
    · rw [if_pos (by omega),if_pos (by omega)]
    rw [if_neg (by omega),if_neg (by omega)]
    have e : ∀ u v, u+v < x+y → sg b u v = sg b v u :=
      fun u v h => ih (u+v+1).toNat (by omega) u v rfl
    rw [e (x-2) (y-b) (by omega), e (x-b) (y-2) (by omega),
      e (x-(b+2)) (y-(b+2)) (by omega),swap_mex]

def shiftEq (b p r x y : Int) := sg b x y = sg b (x+p) (y+r)
def Periodic (b p r : Int) :=
  (∀ x y : Int, 0 ≤ x → x+2 ≤ y → shiftEq b p r x y) ∧
  (∀ x y : Int, p ≤ x → x ≤ y → y < x+(r-p)+2 → shiftEq b (p+r) (p+r) x y)

theorem via_options {b p r x y : Int} (hb : 5 ≤ b) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : shiftEq b p r (x-2) (y-b))
    (d : shiftEq b p r (x-b) (y-2))
    (e : shiftEq b p r (x-(b+2)) (y-(b+2))) : shiftEq b p r x y := by
  unfold shiftEq at *
  rw [sg.eq_1 b x y,sg.eq_1 b (x+p) (y+r),if_neg (by omega),if_neg (by omega),a,d,e]
  congr 2 <;> omega

-- Compare the corners of a parallelogram by three already proved sides.
theorem slide {b p r u v x y : Int}
    (a : shiftEq b p r x y) (d : shiftEq b u v x y)
    (e : shiftEq b p r (x+u) (y+v)) : shiftEq b u v (x+p) (y+r) := by
  unfold shiftEq at *
  rw [←a,d,e]
  congr 1 <;> omega

theorem mirror {b q x y : Int} (hb : 5 ≤ b)
    (h : shiftEq b q q y x) : shiftEq b q q x y := by
  unfold shiftEq at *
  rw [sg_swap b x y hb,h,sg_swap b (y+q) (x+q) hb]

-- Both statements are bounded by the sum at the *translated* point.
def BoundA (b p r n : Int) := ∀ x y : Int, x+y+(p+r) ≤ n →
    0 ≤ x → x+2 ≤ y → shiftEq b p r x y
def BoundB (b p r n : Int) := ∀ x y : Int, x+y+2*(p+r) ≤ n →
    p ≤ x → x ≤ y → y < x+(r-p)+2 → shiftEq b (p+r) (p+r) x y

variable {b p r n : Int}
theorem shifted_band (a : BoundA b p r n) (d : BoundB b p r n) (hp : b+2 ≤ p) (hb : 5 ≤ b)
    (hr : p+2*(b-2) ≤ r) (u v : Int) (hn : u+v+3*(p+r) ≤ n) (hu : p ≤ u)
    (huv : u+2 ≤ v) (hw : v < u+(r-p)+2) :
    shiftEq b (p+r) (p+r) (u+p) (v+r) :=
  slide (a u v (by omega) (by omega) huv) (d u v (by omega) hu (by omega) hw)
    (a _ _ (by omega) (by omega) (by omega))

theorem stepA (hb : 5 ≤ b) (hp : b+2 ≤ p) (hr : p+2*(b-2) ≤ r)
    (h1 : ∀ x y : Int, 0 ≤ x → x < b+2 → x+2 ≤ y → shiftEq b p r x y)
    (h2 : ∀ x y : Int, b+2 ≤ x → x < p+(p+r)+(b+2) → x+2 ≤ y → y < x+b →
      shiftEq b p r x y)
    (a : BoundA b p r n) (d : BoundB b p r n) : BoundA b p r (n+1) := by
  intro x y hn hx hy
  by_cases wall : x < b+2
  · exact h1 x y hx wall hy
  by_cases far : x+b ≤ y
  · exact via_options hb (by omega) (by omega) hx (by omega)
      (a _ _ (by omega) (by omega) (by omega)) (a _ _ (by omega) (by omega) (by omega))
      (a _ _ (by omega) (by omega) (by omega))
  by_cases small : x < p+(p+r)+(b+2)
  · exact h2 x y (by omega) small hy (by omega)
  let u := x-(p+r)
  let v := y-(p+r)
  have ex : u+(p+r) = x := by unfold u; omega
  have ey : v+(p+r) = y := by unfold v; omega
  have h : shiftEq b (p+r) (p+r) (u+p) (v+r) := by
    apply via_options hb (by omega) (by omega) (by omega) (by omega)
    · exact d _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [show u+p-b=u-b+p by omega, show v+r-2=v-2+r by omega]
      exact shifted_band a d hp hb hr _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [show u+p-(b+2)=u-(b+2)+p by omega, show v+r-(b+2)=v-(b+2)+r by omega]
      exact shifted_band a d hp hb hr _ _ (by omega) (by omega) (by omega) (by omega)
  have e := slide (d u v (by omega) (by omega) (by omega) (by omega))
    (a u v (by omega) (by omega) (by omega)) h
  rwa [ex,ey] at e

theorem stepB (hb : 5 ≤ b) (hp : b+2 ≤ p) (hr : p+2*(b-2) ≤ r)
    (h3 : ∀ x y : Int, p ≤ x → x < 2*p+b → x ≤ y → y < x+(r-p)+2 →
      shiftEq b (p+r) (p+r) x y)
    (a : BoundA b p r n) (d : BoundB b p r n) : BoundB b p r (n+1) := by
  intro x y hn hx hy hw
  by_cases h : x < 2*p+b
  · exact h3 x y hx h hy hw
  apply via_options hb (by omega) (by omega) (by omega) (by omega)
  · by_cases hxy : x-2 ≤ y-b
    · exact d _ _ (by omega) (by omega) hxy (by omega)
    · exact mirror hb (d _ _ (by omega) (by omega) (by omega) (by omega))
  · by_cases hd : y-2 < x-b+(r-p)+2
    · exact d _ _ (by omega) (by omega) (by omega) hd
    have e := shifted_band a d hp hb hr (x-b-p) (y-2-r)
      (by omega) (by omega) (by omega) (by omega)
    rwa [show x-b-p+p=x-b by omega, show y-2-r+r=y-2 by omega] at e
  · exact d _ _ (by omega) (by omega) (by omega) (by omega)

theorem reduceD (hb : 5 ≤ b) (hp : b+2 ≤ p) (hr : p+2*(b-2) ≤ r)
    (h1 : ∀ x y : Int, 0 ≤ x → x < b+2 → x+2 ≤ y → shiftEq b p r x y)
    (h2 : ∀ x y : Int, b+2 ≤ x → x < p+(p+r)+(b+2) → x+2 ≤ y → y < x+b →
      shiftEq b p r x y)
    (h3 : ∀ x y : Int, p ≤ x → x < 2*p+b → x ≤ y → y < x+(r-p)+2 →
      shiftEq b (p+r) (p+r) x y) : Periodic b p r := by
  have both : ∀ k : Nat, BoundA b p r k ∧ BoundB b p r k := by
    intro k
    induction k with
    | zero =>
      constructor
      · intro x y hn hx hy; omega
      · intro x y hn hx hy hw; omega
    | succ k ih =>
      rw [Int.natCast_succ]
      exact ⟨stepA hb hp hr h1 h2 ih.1 ih.2, stepB hb hp hr h3 ih.1 ih.2⟩
  constructor
  · intro x y hx hy
    exact (both (x+y+(p+r)).toNat).1 x y (by omega) hx hy
  · intro x y hx hy hw
    exact (both (x+y+2*(p+r)).toNat).2 x y (by omega) hx hy hw

end Grundy
