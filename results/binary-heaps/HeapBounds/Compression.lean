import HeapBounds.EraseLaw
import HeapBounds.CoefficientError
import HeapBounds.NavLength
import HeapBounds.NavPotential

/-!
# A second computation of the finite-height terms for adaptive heaps

Second edition, Sections 6.2 and 6.3. All probabilities, prices and ledgers
refer to the archived construction, before any clipping or rounding.
The numerical evaluations in the paper are separate exact calculations.

* LowVisits computes three generating polynomials for ordinary routing.
* Compressed reduces a price on an arbitrary word to three increments.
* Compressed.eight verifies the resulting sum against the original ledgers.
* Compressed.truncation gives the tail estimate at every height at least 50.
* Compressed.Rows treats the price lists of ordinary and guarded parents.
* Compressed.Pending verifies the one adjustment at the 63-key boundary.
-/

/-! Section 6.2, directly for the ordinary routing operator of HeapBounds.
    False is low, true is high. All identities hold for any real argument,
    including 1, where we use the polynomial interpretation of the quotient. -/

namespace HeapBounds.LowVisits
open Truncation.Routing Upper.Nav Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false

/-- The word contributes one monomial to P, also to E if it ends high. -/
def P (z : ℝ) (w : Word) : ℝ := z ^ w.count false
def E (z : ℝ) (w : Word) : ℝ := P z w * lastHigh w

/-- Each high contributes z raised to its number of preceding lows. -/
def T (z : ℝ) : Pay
  | [] => 0
  | false :: w => z * T z w
  | true :: w => 1 + T z w

def g (m : ℕ) (z : ℝ) := 1 + (z - 1) * pl m

theorem p_low (z : ℝ) (w : Word) : P z (false :: w) = z * P z w := by
  simp [P, pow_succ, mul_comm]

theorem p_snoc (z : ℝ) (w : Word) (b : Bool) :
    P z (w ++ [b]) = if b then P z w else z * P z w := by
  cases b <;> simp [P, List.count_append, pow_succ, mul_comm]

theorem t_snoc (z : ℝ) (w : Word) (b : Bool) :
    T z (w ++ [b]) = T z w + if b then P z w else 0 := by
  induction w with
  | nil => cases b <;> simp [T, P]
  | cons x w ih =>
    cases x <;> cases b <;> simp [T, ih, P, pow_succ] <;> ring

/-- On the selected side the observation is a P + d T.
    Off that side we allow the extra last-high term to test that a
    terminal high never survives a change of direction. -/
def test (z a b c d : ℝ) : Law := fun s =>
  (if s.1 then a else b + c * lastHigh s.2) * P z s.2 + d * T z s.2

def both (m : ℕ) (w : Word) (f : Law) :=
  scan m w f (false, []) + scan m w f (true, [])

theorem both_snoc (m : ℕ) (w : Word) (x : Bool) (f : Law) :
    both m (w ++ [x]) f = both m w (next m x f) := by
  simp only [both, scan_append, scan]

theorem high_step (m : ℕ) (z a b c d : ℝ) :
    next m true (test z a b c d) = test z (a + d) b c d := by
  funext s
  rcases s with ⟨_ | _,w⟩ <;> simp [next, emit, test, p_snoc, t_snoc]
  ring

theorem low_step (m : ℕ) (z a b c d : ℝ) :
    next m false (test z a b c d) =
      test z (ph m * (a+d) + pl m * (a+b) * z)
        (ph m * b + pl m * (a+b)) ((ph m + pl m) * c) d := by
  funext s
  have h : ph m = 1 - 2 * pl m := by linarith only [ph_pl m]
  rcases s with ⟨_ | _,w⟩ <;> simp [next, emit, test, p_snoc, t_snoc, snoc, h] <;> ring

theorem paired (m : ℕ) (z : ℝ) (w : Word) (a b c d : ℝ) :
    both m w (test z a b c d) =
      (a+b)*P (g m z) w + d*(T (g m z) w +
        ph m * ∑ i ∈ range (w.count false), g m z ^ i) := by
  induction w using List.reverseRecOn generalizing a b c d with
  | nil => simp [both, scan, test, P, T, lastHigh, add_comm]
  | append_singleton w x ih =>
    rw [both_snoc, p_snoc, t_snoc, List.count_append]
    cases x
    · rw [low_step, ih]
      simp only [List.count_cons_self, List.count_nil, zero_add, Bool.false_eq_true,
        ite_false, add_zero, sum_range_succ]
      rw [show ph m = 1 - 2 * pl m by linarith only [ph_pl m]]
      unfold g P
      ring
    · rw [high_step, ih]
      simp
      ring

theorem twice_route (m : ℕ) (f : Pay) (w : Word) :
    2 * route m f w = both m (false :: w) (fun s => f s.2) := by
  unfold route both
  ring

theorem route_P (m : ℕ) (z : ℝ) (w : Word) :
    route m (P z) w = g m z * P (g m z) w := by
  have h := paired m z (false :: w) 1 1 0 0
  have t : test z 1 1 0 0 = fun s => P z s.2 := by funext s; simp [test]
  simp [t, p_low] at h
  linarith only [h, twice_route m (P z) w]

theorem route_T (m : ℕ) (z : ℝ) (w : Word) :
    2 * route m (T z) w = g m z * T (g m z) w +
      ph m * ∑ i ∈ range (w.count false + 1), g m z ^ i := by
  rw [twice_route]
  have t : test z 0 0 0 1 = fun s => T z s.2 := by funext s; simp [test]
  simpa [t, T] using paired m z (false :: w) 0 0 0 1

theorem terminal_step (m : ℕ) (z : ℝ) (x : Bool) :
    next m x (fun s => E z s.2) = test z (if x then 1 else ph m) 0 1 0 := by
  funext s
  have h : ph m = 1 - 2 * pl m := by linarith only [ph_pl m]
  rcases s with ⟨b,w⟩
  cases b <;> cases x <;> simp [next, emit, E, test, p_snoc, snoc, h] <;> ring

theorem end_snoc (m : ℕ) (z : ℝ) (w : Word) (x : Bool) :
    both m (w ++ [x]) (fun s => E z s.2) =
      (if x then 1 else ph m) * P (g m z) w := by
  rw [both_snoc, terminal_step, paired]
  ring

theorem route_E (m : ℕ) (z : ℝ) (w : Word) :
    2 * route m (E z) w = g m z * E (g m z) w +
      ph m * (P (g m z) w - E (g m z) w) := by
  rw [twice_route]
  cases w using List.reverseRecOn with
  | nil => simpa [E, P, lastHigh] using end_snoc m z [] false
  | append_singleton w x =>
    rw [← List.cons_append, end_snoc, p_low]
    cases x <;> simp [E, snoc, p_snoc]

theorem geometric (a : ℝ) (n : ℕ) :
    (1-a) * ∑ i ∈ range (n+1), a^i = 1-a*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- The third substitution with the denominator cleared. The undivided
    polynomial in route_T also gives the value where g = 1. -/
theorem route_T_product (m : ℕ) (z : ℝ) (w : Word) :
    (1-g m z) * (2*route m (T z) w - g m z * T (g m z) w) =
      ph m * (1-g m z * P (g m z) w) := by
  rw [route_T, add_sub_cancel_left, mul_left_comm, geometric]
  rfl

/- Marginalizing over an arbitrary number of further ancestors. -/

theorem iter_scale (k : ℕ) (a : ℝ) (f : Pay) (d : ℕ) (w : Word) :
    iter k (fun x => a*f x) d w = a*iter k f d w := by
  have line (m : ℕ) (v : Word) (b : Law) (s : State) :
      scan m v (fun z => a * b z) s = a * scan m v b s := by
    induction v generalizing s with
    | nil => rfl
    | cons t v ih =>
      cases t <;> simp only [scan, next, ite_true, Bool.false_eq_true, ite_false, ih]
      ring
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simp only [iter, route, ih, line _ _ (fun z => iter k f d z.2)]
    ring

def size (k : ℕ) := 2^(k+1)-1

theorem step_P (k d : ℕ) (z : ℝ) (w : Word) :
    iter k (P z) (d+1) w = g (size k) z * iter (k+1) (P (g (size k) z)) d w := by
  rw [← advance, ← iter_scale]
  exact congrArg (fun f => iter (k+1) f d w) (funext (route_P (size k) z))

theorem step_E (k d : ℕ) (z : ℝ) (w : Word) :
    let q := g (size k) z
    2 * iter k (E z) (d+1) w =
      q * iter (k+1) (E q) d w +
        ph (size k) * (iter (k+1) (P q) d w - iter (k+1) (E q) d w) := by
  dsimp only
  rw [← advance, ← iter_scale, ← iter_scale, ← Inventory.Routed.sub_iter,
      ← iter_scale, ← iter_add]
  exact congrArg (fun f => iter (k+1) f d w) (funext (route_E (size k) z))

theorem step_T (k d : ℕ) (z : ℝ) (w : Word) :
    let q := g (size k) z
    2 * iter k (T z) (d+1) w =
      q * iter (k+1) (T q) d w +
        ph (size k) * iter (k+1) (fun y => ∑ i ∈ range (y.count false + 1), q^i) d w := by
  dsimp only
  rw [← advance, ← iter_scale, ← iter_scale, ← iter_scale, ← iter_add]
  exact congrArg (fun f => iter (k+1) f d w) (funext (route_T (size k) z))

theorem size_pos (k : ℕ) : 0 < (size k : ℝ) := by
  have h : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  unfold size
  rw [pow_succ]
  exact_mod_cast (show 0 < (2:ℕ)^k * 2 - 1 by omega)

theorem g_eq (k : ℕ) (z : ℝ) :
    g (size k) z = 1 + (z-1) * ((size k : ℝ) / size (k+1)) := by
  have e : 2*size k+1 = size (k+1) := by
    have h : 1 ≤ (2:ℕ)^(k+1) := Nat.one_le_two_pow
    unfold size
    rw [pow_succ 2 (k+1)]
    omega
  rw [g, pl, e]

/-- The low-count polynomial is a product of linear factors at every height. -/
theorem low_product (k d : ℕ) (z : ℝ) :
    iter k (P z) d [] =
      ∏ i ∈ range d, (1+(z-1)*((size k : ℝ)/size (k+i+1))) := by
  induction d generalizing k z with
  | zero => simp [iter,P]
  | succ d ih =>
    rw [step_P, ih, prod_range_succ', Nat.add_zero, mul_comm, g_eq]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show k+1+i+1=k+(i+1)+1 by omega]
    have hn := size_pos (k+1)
    have hi := size_pos (k+(i+1)+1)
    field_simp
    ring

end
end HeapBounds.LowVisits

/-! Price reduction in Section 6.2.
    Start with the published price of an unflagged 63-key state.
    Prove that erasing a nonfinal high works for all ordinary and guarded
    parents, including both orientations and the signed open-fill kernel. -/

namespace HeapBounds.Compressed
open Guard Guard.Letter Guard.Mark Guard.Law
open Truncation.Concrete Truncation.Concrete.Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

def repeatFee (f : Price) (a : Word) := f (a ++ [H,H]) - f (a ++ [H])

def Erases (f : Price) : Prop :=
  ∀ (a : Word) (x : Letter) (w : Word),
    f (a ++ H :: x :: w) = f (a ++ x :: w) + repeatFee f a

theorem Erases.prepend {f : Price} (hf : Erases f) (b : Letter) :
    Erases (fun w => f (b :: w)) :=
  fun a x w => hf (b :: a) x w

theorem Erases.emit {f : Price} (hf : Erases f) (e : Guard.Step) (i : Bool) :
    Erases (fun w => f (e.emit i w)) := by
  unfold Guard.Step.emit
  split
  · exact hf.prepend _
  · exact hf

theorem boundary (d : Truncation.Concrete.Dist layer5.S) : Erases (plainCost d) := by
  have again (a : Word) :
      repeatFee (plainCost d) (a ++ [H]) = repeatFee (plainCost d) a := by
    have t := Count.High.Steady.substring d a [] 2
    change plainCost d (a ++ [H,H,H]) = _ at t
    simp only [repeatFee, List.append_assoc, List.cons_append, List.nil_append]
    push_cast at t
    linarith only [t]
  intro a x w
  induction w generalizing a x with
  | nil =>
    cases x with
    | L => exact Count.Erase.one d a []
    | H => unfold repeatFee; ring
  | cons b w ih =>
    cases x with
    | L => exact Count.Erase.one d a (b :: w)
    | H =>
      have t := ih (a ++ [H]) b
      rw [again] at t
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using t

theorem shift_left {m : ℕ} (hm : 1 < m) (w : Word) (t : Mark) (f g : Price) (b : ℝ) :
    cost m w t (fun v => f v + b) g = cost m w t f g + b := by
  rw [separate, separate, eval_add, eval_const, marginal_mass hm]
  ring

theorem shift_right {m : ℕ} (hm : 1 < m) (w : Word) (t : Mark) (f g : Price) (b : ℝ) :
    cost m w t f (fun v => g v + b) = cost m w t f g + b := by
  rw [separate, separate, eval_add, eval_const, marginal_mass hm]
  ring

theorem fixed_side {m : ℕ} {i : Bool} {t : Mark} {x : Letter}
    (ht : t = D i ∨ t = E i) {r : ℝ} {e : Guard.Step} (he : (r,e) ∈ transitions m t x) :
    e.side = i := by
  rcases ht with rfl | rfl
  · simp [transitions, Guard.ordinary] at he
    rcases he with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  · cases x <;> simp [transitions] at he
    · rcases he with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
    · obtain ⟨_,rfl⟩ := he
      rfl

theorem eval_pointwise {α : Type} {l : Guard.Law α} {f g : α → ℝ}
    (h : ∀ r e, (r,e) ∈ l → f e = g e) : eval l f = eval l g := by
  unfold eval
  congr 1
  apply List.map_congr_left
  rintro ⟨r,e⟩ he
  rw [h r e he]

/-- A high on the chosen child adds its repeated fee if the child
    must be visited again on the very next step. -/
theorem child_extra {m : ℕ} (hm : 1 < m) {f : Price} (hf : Erases f)
    (g : Price) (i : Bool) (t : Mark) (ht : t = D i ∨ t = E i) (x : Letter) (w : Word) :
    side i m (x :: w) t (prefixPrice H f) g =
      side i m (x :: w) t f g + repeatFee f [] := by
  have h (b : Letter) : (fun v => f (H :: b :: v)) =
      fun v => f (b :: v) + repeatFee f [] := funext (hf [] b)
  have aux : repeatFee f [] = eval (transitions m t x) (fun _ => repeatFee f []) := by
    rw [eval_const, transition_mass hm, one_mul]
  cases i <;> simp only [side, ite_true, Bool.false_eq_true, ite_false, cost] <;>
    rw [aux, ← eval_add] <;> apply eval_pointwise <;> intro r e he <;>
    have hs := fixed_side ht he <;>
    simp only [prefixPrice, Guard.Step.emit, hs, ite_true, Bool.false_eq_true, ite_false,
      Bool.true_eq_false, h]
  · rw [shift_left hm, add_assoc]
  · rw [shift_right hm, add_assoc]

theorem directed_front {m : ℕ} (hm : 1 < m) {f : Price} (hf : Erases f)
    (g : Price) (x : Letter) (w : Word) :
    cost m (H :: x :: w) (D false) f g =
      cost m (x :: w) (D false) f g + (1 + repeatFee f []) := by
  have e := child_extra hm hf g false (D false) (Or.inl rfl) x w
  simp only [side, Bool.false_eq_true, ite_false] at e
  rw [ordinaryH, e]
  ring

theorem guarded_front {m : ℕ} (hm : 1 < m) {f : Price} (hf : Erases f)
    (g : Price) (i : Bool) (x : Letter) (w : Word) :
    side i m (H :: x :: w) (E i) f g =
      side i m (x :: w) (E i) f g + (1 + bit i + repeatFee f []) := by
  rw [guardH, child_extra hm hf g i _ (Or.inr rfl)]
  ring

theorem front {m : ℕ} (hm : 1 < m) {f g : Price} (hf : Erases f) (hg : Erases g)
    (t : Mark) (x : Letter) (w : Word) :
    cost m (H :: x :: w) t f g =
      cost m (x :: w) t f g + (cost m [H,H] t f g - cost m [H] t f g) := by
  cases t with
  | U =>
    rw [unknownCost, unknownCost m w x, unknownCost m [H] H, unknownCost m [] H]
    rw [directed_front hm hf, directed_front hm hg,
      directed_front hm hf g H [], directed_front hm hg f H []]
    unfold Prob.combine
    ring
  | D i =>
    cases i
    · rw [directed_front hm hf g x w, directed_front hm hf g H []]
      ring
    · simp only [(symmetric m _ f g).2]
      rw [directed_front hm hg f x w, directed_front hm hg f H []]
      ring
  | E i =>
    cases i
    · have a := guarded_front hm hf g false x w
      have b := guarded_front hm hf g false H []
      simp only [side, Bool.false_eq_true, ite_false] at a b
      linarith only [a, b]
    · have a := guarded_front hm hg f true x w
      have b := guarded_front hm hg f true H []
      simp only [side, ite_true] at a b
      linarith only [a, b]

theorem eval_sub {α} (d : Guard.Law α) (f g : α → ℝ) :
    eval d (fun a => f a - g a) = eval d f - eval d g := by
  have h := eval_add d (fun a => f a - g a) g
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem parent {m : ℕ} (hm : 1 < m) {f g : Price} (hf : Erases f) (hg : Erases g)
    (t : Mark) : Erases (fun w => cost m w t f g) := by
  intro a x w
  induction a generalizing t f g with
  | nil => exact front hm hf hg t x w
  | cons b a ih =>
    simp only [repeatFee, List.cons_append, cost]
    rw [← eval_sub, ← eval_add]
    apply congrArg (eval _)
    funext e
    have h := ih (hf.emit e false) (hg.emit e true) e.next
    dsimp only [repeatFee] at h
    rw [h]
    ring

theorem change_erase {m : ℕ} (hm : 1 < m) {f g : Price} (hf : Erases f) (hg : Erases g) :
    Erases (fun w => Guard.change m w f g) := by
  intro a x w
  simp only [repeatFee, Guard.change, Regroup.guardDelta]
  have h (t : Mark) := parent hm hf hg t a x w
  dsimp only [repeatFee] at h
  rw [h (D false), h (E false), h (E true)]
  ring

theorem change_empty {m : ℕ} (hm : 1 < m) (f g : Price) :
    Guard.change m [] f g = 1 := by
  have ge : 1 < (m : ℝ) := by exact_mod_cast hm
  have nz : 2*(m:ℝ)-1 ≠ 0 := by linarith
  simp only [Guard.change, Regroup.guardDelta, cost]
  rw [add_assoc, ← add_mul, ← add_div, show (m:ℝ)-1+m=2*m-1 by ring, div_self nz]
  ring

/- The three increments for each possible number of preceding low visits. -/

def lows (i : ℕ) := List.replicate i L
def X (f : Price) (i : ℕ) := f (lows (i+1)) - f (lows i)
def Y (f : Price) (i : ℕ) := f (lows i ++ [H]) - f (lows i)
def Z (f : Price) (i : ℕ) := repeatFee f (lows i)

theorem lows_cons (i : ℕ) : lows (i+1) = L :: lows i := by
  simp [lows, List.replicate_succ]

theorem lows_append (i : ℕ) : lows (i+1) = lows i ++ [L] := by
  simp [lows, List.replicate_add]

theorem shift_low (f : Price) (i : ℕ) :
    X (prefixPrice L f) i = X f (i+1) ∧
    Y (prefixPrice L f) i = Y f (i+1) ∧
    Z (prefixPrice L f) i = Z f (i+1) := by
  simp only [prefixPrice, X,Y,Z,repeatFee,lows_cons,List.cons_append,and_self]

theorem shift_high_zero {f : Price} (hf : Erases f) :
    X (prefixPrice H f) 0 = X f 0 - Y f 0 + Z f 0 ∧
    Y (prefixPrice H f) 0 = Z f 0 ∧
    Z (prefixPrice H f) 0 = Z f 0 := by
  have a := hf [] L []
  have b := hf [] H [H]
  simp [X,Y,Z,repeatFee,prefixPrice,lows] at a b ⊢
  constructor <;> linarith only [a,b]

theorem shift_high_succ {f : Price} (hf : Erases f) (i : ℕ) :
    X (prefixPrice H f) (i+1) = X f (i+1) ∧
    Y (prefixPrice H f) (i+1) = Y f (i+1) ∧
    Z (prefixPrice H f) (i+1) = Z f (i+1) := by
  have erase (w : Word) : f (H :: L :: w) = f (L :: w) + repeatFee f [] := hf [] L w
  simp only [prefixPrice, X,Y,Z,repeatFee,lows_cons,List.cons_append,erase,
    add_sub_add_right_eq_sub,and_self]

open Truncation Upper.Nav Finset

/-- Add a fee for each high, indexed by the number of earlier lows. -/
def ticks (z : ℕ → ℝ) (i : ℕ) : Routing.Pay
  | [] => 0
  | false :: w => ticks z (i+1) w
  | true :: w => z i + ticks z i w

/-- A terminal high costs Y in place of Z. -/
theorem word_price {f : Price} (hf : Erases f) (i : ℕ) (w : Routing.Word) :
    f (lows i ++ letters w) = f (lows i) +
      ∑ j ∈ range (w.count false), X f (i+j) +
      lastHigh w * (Y f (i+w.count false) - Z f (i+w.count false)) +
      ticks (Z f) i w := by
  induction w generalizing i with
  | nil => simp [letters,lastHigh,ticks]
  | cons t w ih =>
    cases t
    · have a : lastHigh (false :: w) = lastHigh w := by cases w <;> simp [lastHigh]
      rw [show letters (false :: w) = L :: letters w by rfl,
        show lows i ++ L :: letters w = lows (i+1) ++ letters w by
          rw [lows_append, List.append_assoc]; rfl, ih, a]
      simp only [List.count_cons_self,sum_range_succ',Nat.add_zero,ticks]
      simp only [Nat.add_assoc, Nat.add_comm 1]
      unfold X
      ring
    · cases w with
      | nil =>
        simp [letters, lastHigh, ticks, Y,Z,repeatFee]
        ring
      | cons b w =>
        have h := hf (lows i) (if b then H else L) (letters w)
        rw [show letters (true :: b :: w) = H :: (if b then H else L) :: letters w by rfl,
          h, show (if b then H else L) :: letters w = letters (b :: w) by rfl, ih]
        simp only [ticks,lastHigh,List.cons_ne_nil,ite_false,List.count_cons_of_ne
          (by decide : true ≠ false)]
        unfold Z
        ring

def atLow (i : ℕ) : Routing.Pay := fun w => if w.count false = i then 1 else 0
def more (i : ℕ) : Routing.Pay := fun w => if i < w.count false then 1 else 0
def ends (i : ℕ) : Routing.Pay := fun w => if w.count false = i then lastHigh w else 0
def tick (i : ℕ) (j : ℕ) : ℝ := if j = i then 1 else 0
def highs (i : ℕ) := ticks (tick i) 0

theorem ticks_sum (z : ℕ → ℝ) (n i : ℕ) (w : Routing.Word) (hn : i+w.length ≤ n) :
    ticks z i w = ∑ j ∈ range n, ticks (tick j) i w * z j := by
  induction w generalizing i with
  | nil => simp [ticks]
  | cons a w ih =>
    cases a
    · simp only [ticks]
      apply ih
      rw [List.length_cons] at hn
      omega
    · rw [List.length_cons] at hn
      simp only [ticks,add_mul,sum_add_distrib,ih i (by omega)]
      congr 1
      simp [tick,ite_mul,show i < n by omega]

theorem terminal (z : ℕ → ℝ) (n : ℕ) (w : Routing.Word) (hn : w.length ≤ n) :
    (∑ i ∈ range n, ends i w * z i) = lastHigh w * z (w.count false) := by
  by_cases h : w.count false < n
  · simp [ends,ite_mul,h]
  have hz : lastHigh w = 0 := by
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x =>
      cases x
      · exact snoc w false
      · simp only [List.length_append,List.length_cons,List.length_nil] at hn
        simp [List.count_append] at h
        have e := List.count_le_length (a := false) (l := w)
        omega
  simp [ends,hz]

theorem pointwise {f : Price} (hf : Erases f) (n : ℕ) (w : Routing.Word)
    (hn : w.length ≤ n) :
    f (letters w) = f [] + ∑ i ∈ range n, (more i w * X f i + ends i w * Y f i +
      (highs i w - ends i w) * Z f i) := by
  have he := List.count_le_length (a := false) (l := w)
  have e := word_price hf 0 w
  simp only [Nat.zero_add, show lows 0 = [] by rfl, List.nil_append] at e
  have a : (∑ i ∈ range n, more i w * X f i) = ∑ i ∈ range (w.count false), X f i := by
    have s : (range n).filter (fun i => i < w.count false) = range (w.count false) := by
      ext i
      simp
      omega
    simp only [more,ite_mul,one_mul,zero_mul,← sum_filter,s]
  have b (z : ℕ → ℝ) := terminal z n w hn
  have c := ticks_sum (Z f) n 0 w (by simpa)
  simp only [sub_mul, sum_add_distrib, sum_sub_distrib, a, b, highs, ← c, e]
  ring

/- Exact averaging under the published routing operator. -/
open Truncation.Routing (Pay iter route scan next)

theorem scan_support (m : ℕ) (v : Routing.Word) (s : Routing.State) (f g : Routing.Law)
    (h : ∀ r : Routing.State, r.2.length ≤ s.2.length + v.length → f r = g r) :
    scan m v f s = scan m v g s := by
  induction v generalizing s with
  | nil => exact h s (by simp)
  | cons a v ih =>
    have e (b c : Bool) :
        scan m v f (b, Routing.emit s c) = scan m v g (b, Routing.emit s c) := by
      apply ih
      intro r hr
      apply h
      simp only [List.length_cons]
      dsimp only [Routing.emit] at hr
      split at hr <;> try simp at hr
      all_goals omega
    cases a <;> simp only [scan,next,ite_true,Bool.false_eq_true,ite_false,e]

theorem iter_support (k d : ℕ) (w : Routing.Word) (f g : Pay)
    (h : ∀ u : Routing.Word, u.length ≤ w.length + d → f u = g u) :
    iter k f d w = iter k g d w := by
  induction d generalizing w with
  | zero => exact h w (by simp)
  | succ d ih =>
    have e (m : ℕ) (b : Bool) :
        scan m (false :: w) (fun y => iter k f d y.2) (b,[]) =
        scan m (false :: w) (fun y => iter k g d y.2) (b,[]) := by
      apply scan_support
      intro r hr
      apply ih
      intro u hu
      apply h
      simp only [List.length_cons,List.length_nil] at hr
      omega
    simp only [iter,route,e]

theorem iter_mul (k d : ℕ) (w : Routing.Word) (f : Pay) (r : ℝ) :
    iter k (fun u => f u * r) d w = iter k f d w * r := by
  simp only [mul_comm _ r, LowVisits.iter_scale]

theorem iter_sum (k d : ℕ) (w : Routing.Word) (n : ℕ) (f : ℕ → Pay) :
    iter k (fun u => ∑ i ∈ range n, f i u) d w =
      ∑ i ∈ range n, iter k (f i) d w := by
  induction n with
  | zero => simp [iter_const]
  | succ n ih => simp only [sum_range_succ,iter_add,ih]

/- Coefficient identities linking the substitutions to the dot product.
   P has degree at most d. For E and T the last possible index is d-1. -/

theorem average_series (k d n : ℕ) (p : Pay) (u : ℕ → Pay) (z : ℝ)
    (h : ∀ w : Routing.Word, w.length ≤ d → p w = ∑ i ∈ range n, u i w * z^i) :
    iter k p d [] = ∑ i ∈ range n, iter k (u i) d [] * z^i := by
  rw [iter_support k d [] p (fun w => ∑ i ∈ range n, u i w * z^i)
      (fun w hw => h w (by simpa using hw)),
    iter_sum k d [] n (fun i w => u i w * z^i)]
  simp only [iter_mul]

theorem P_coefficients (k d : ℕ) (z : ℝ) :
    iter k (LowVisits.P z) d [] =
      ∑ i ∈ range (d+1), iter k (atLow i) d [] * z^i := by
  apply average_series
  intro w hw
  have h : w.count false < d+1 := Nat.lt_succ_of_le (List.count_le_length.trans hw)
  simp [LowVisits.P,atLow,ite_mul,h]

theorem E_coefficients (k d : ℕ) (z : ℝ) :
    iter k (LowVisits.E z) d [] =
      ∑ i ∈ range d, iter k (ends i) d [] * z^i := by
  apply average_series
  intro w hw
  rw [terminal (fun i => z^i) d w hw,LowVisits.E,LowVisits.P,mul_comm]

theorem ticks_power (z : ℝ) (i : ℕ) (w : Routing.Word) :
    ticks (fun j => z^j) i w = z^i * LowVisits.T z w := by
  induction w generalizing i with
  | nil => simp [ticks,LowVisits.T]
  | cons b w ih =>
    cases b <;> simp only [ticks,LowVisits.T,ih,pow_succ] <;> ring

theorem T_coefficients (k d : ℕ) (z : ℝ) :
    iter k (LowVisits.T z) d [] =
      ∑ i ∈ range d, iter k (highs i) d [] * z^i := by
  apply average_series
  intro w hw
  simpa only [ticks_power,pow_zero,one_mul,highs] using
    ticks_sum (fun i => z^i) d 0 w (by simpa using hw)

theorem low_tail (k d i : ℕ) :
    iter k (more i) d [] = 1 - ∑ j ∈ range (i+1), iter k (atLow j) d [] := by
  have e : more i = fun w => 1 - ∑ j ∈ range (i+1), atLow j w := by
    funext w
    by_cases h : i < w.count false
    · simp [more,h,atLow,show ¬(w.count false < i+1) by omega]
    · simp [more,h,atLow,show w.count false < i+1 by omega]
  rw [e,Inventory.Routed.sub_iter,iter_const,iter_sum k d [] (i+1) atLow]

/-- The finite dot product of the word statistics and the price increments. -/
def dot (k d : ℕ) (f : Price) :=
  ∑ i ∈ range d, (iter k (more i) d [] * X f i + iter k (ends i) d [] * Y f i +
    (iter k (highs i) d [] - iter k (ends i) d []) * Z f i)

theorem routed {f : Price} (hf : Erases f) (k d : ℕ) :
    iter k (fun w => f (letters w)) d [] = f [] + dot k d f := by
  let terms (i : ℕ) (w : Routing.Word) :=
    more i w * X f i + ends i w * Y f i + (highs i w - ends i w) * Z f i
  have h (w : Routing.Word) (hw : w.length ≤ [].length (α := Bool) + d) :
      f (letters w) = f [] + ∑ i ∈ range d, terms i w := by
    apply pointwise hf
    simpa using hw
  rw [iter_support k d [] _ (fun w => f [] + ∑ i ∈ range d, terms i w) h,
    iter_add k (fun _ => f []) (fun w => ∑ i ∈ range d, terms i w),
    iter_const,iter_sum k d [] d terms]
  simp only [terms,dot,iter_add,iter_mul,Inventory.Routed.sub_iter]

theorem empty_weight (w : Routing.Word) :
    atLow 0 w - ends 0 w = (if w = [] then 1 else 0) := by
  cases w using List.reverseRecOn with
  | nil => simp [atLow,ends,lastHigh]
  | append_singleton w x =>
    cases x <;> simp [atLow,ends,List.count_append,snoc]

/-- Designated formation includes a low even if there are no further visits. -/
theorem formation {m : ℕ} (hm : 1 < m) {f g : Price} (hf : Erases f) (hg : Erases g)
    (k d : ℕ) :
    let delta := fun w => Guard.change m w f g
    iter k (fun w => Guard.charge m f g .formation (letters w)) d [] =
      1 + X delta 0 + dot k d (prefixPrice L delta) := by
  let delta := fun w => Guard.change m w f g
  have a : Erases (prefixPrice L delta) := (change_erase hm hf hg).prepend L
  change iter k (fun w => prefixPrice L delta (letters w)) d [] = _
  rw [routed a]
  have h : delta [] = 1 := change_empty hm f g
  change delta [L] + _ = 1 + (delta [L] - delta []) + _
  rw [h]
  ring

/-- The first-visit comparison is omitted exactly on the empty word. -/
theorem first_visit {m : ℕ} (hm : 1 < m) {f g : Price} (hf : Erases f) (hg : Erases g)
    (k d : ℕ) :
    let delta := fun w => Guard.change m w f g
    iter k (fun w => Guard.charge m f g .firstVisit (letters w)) d [] =
      1 - iter k (atLow 0) d [] + iter k (ends 0) d [] + dot k d delta := by
  let delta := fun w => Guard.change m w f g
  have p : (fun w => Guard.charge m f g .firstVisit (letters w)) =
      fun w => delta (letters w) - (atLow 0 w - ends 0 w) := by
    funext w
    rw [empty_weight]
    cases w
    · have h : delta [] = 1 := change_empty hm f g
      change (0:ℝ) = delta [] - 1
      rw [h,sub_self]
    · simp only [List.cons_ne_nil, ite_false, sub_zero]
      rfl
  dsimp only
  rw [p,Inventory.Routed.sub_iter,Inventory.Routed.sub_iter,
    routed (change_erase hm hf hg),change_empty hm]
  ring

/- Connect the dot products to the actual finite-height ledgers.
   The population may be any distribution on each allowed input type. -/

open Pricing

theorem ordinary5 (b : Populations) (K : ℕ) :
    b.kernels.series.ordinary K =
      fixed K + (b63 + (plainCost b.base [] + dot 5 (K-5) (plainCost b.base)))/64 := by
  have e : b.kernels.ordinary.total = fun w => plainCost b.base (letters w) := by
    funext w
    exact run5.fromLaw_total (k := 5) (F := 51) (by decide) (by norm_num) b.base w
  change fixed K + (b63 + iter 5 b.kernels.ordinary.total (K-5) [])/64 = _
  rw [e,routed (boundary _)]

def price5 (b : Populations) (alt : Bool) := plainCost (thirtyOne.initial b.first5 alt)

theorem first5_price (b : Populations) (K : ℕ) :
    b.kernels.series.firstFive K = scale5 *
      (1 - iter 5 (atLow 0) (K-5) [] + iter 5 (ends 0) (K-5) [] +
        dot 5 (K-5) (price5 b true) - dot 5 (K-5) (price5 b false)) := by
  have a : b.kernels.firstFive.after.total = fun w => price5 b true (letters w) := by
    funext w
    exact run5.fromLaw_total (k := 5) (F := finishBound 5) (by decide)
      (by norm_num [finishBound]) (thirtyOne.initial b.first5 true) w
  have c : b.kernels.firstFive.before.total = fun w => price5 b false (letters w) := by
    funext w
    exact run5.fromLaw_total (k := 5) (F := finishBound 5) (by decide)
      (by norm_num [finishBound]) (thirtyOne.initial b.first5 false) w
  have eq : price5 b true [] = price5 b false [] := by
    have e := b.empty
    rw [a,c] at e
    exact e
  have t : Switch.test 1 = fun w => (1:ℝ) - (atLow 0 w - ends 0 w) := by
    funext w
    rw [empty_weight]
    cases w <;> simp [Switch.test]
  have h (v : Bool) : Erases (price5 b v) := boundary _
  change scale5 * iter 5 b.kernels.firstFive.diff (K-5) [] = _
  unfold Switch.diff
  rw [t,a,c,Inventory.Routed.sub_iter,iter_add,
    Inventory.Routed.sub_iter,Inventory.Routed.sub_iter,iter_const,routed (h true),routed (h false),
    eq]
  ring

section Upper

variable {m v c p : ℕ} {a : Level m v c p} {ne : IsEmpty a.Pending}

def Ready (a : Level m v c p) (ne : IsEmpty a.Pending) :=
  ∀ x, Erases (a.pay ne x)

theorem Ready.above (ha : Ready a ne) (hm : 1 < m) :
    Ready (a.upper ne) ⟨fun z => Empty.elim z⟩ := by
  change ∀ z : a.Next, Erases (fun w => (a.joined ne).quote z w)
  intro z
  rw [show (fun w => (a.joined ne).quote z w) = fun w => a.predict ne w z from
    funext (fun w => a.projection ne hm w z)]
  rcases z with (⟨x,y⟩ | ⟨i,x,y⟩) | (⟨x,y⟩ | ⟨x,y⟩)
  · exact parent hm (ha x) (ha y) (D false)
  · cases i
    · exact parent hm (ha (.inl x)) (ha y) (E false)
    · exact parent hm (ha y) (ha (.inl x)) (E true)
  · exact parent hm (ha x) (ha y) U
  · exact (ne.false x).elim

theorem Ready.selected (ha : Ready a ne) (b : Truncation.Concrete.Dist a.Pair) (side : Bool) :
    Erases (a.selectedPrice ne b side) := by
  intro r t w
  have h (x : a.Pair) := ha (.inl (if side then x.2 else x.1)) r t w
  have s := congrArg b.eval (funext h)
  simp only [repeatFee,Dist.add,Dist.sub] at s
  exact s

theorem ready5 : Ready layer5 sealed5 := by
  intro x
  exact boundary (Dist.point x)

theorem sealed6 : IsEmpty layer6.Pending := ⟨fun z => Empty.elim z⟩
theorem sealed7 : IsEmpty layer7.Pending := ⟨fun z => Empty.elim z⟩

theorem ready6 : Ready layer6 sealed6 := ready5.above (by decide)
theorem ready7 : Ready layer7 sealed7 := ready6.above (by decide)

def delta (a : Level m v c p) (ne : IsEmpty a.Pending) (b : Concrete.Dist a.Pair) : Price :=
  fun w => Guard.change m w (a.selectedPrice ne b false) (a.selectedPrice ne b true)

def F (k K : ℕ) (s : Price) := 1 + X s 0 + dot k (K-k) (prefixPrice L s)
def J (k K : ℕ) (s : Price) :=
  1 - iter k (atLow 0) (K-k) [] + iter k (ends 0) (K-k) [] + dot k (K-k) s

variable {k : ℕ} (hv : v+2+1 ≤ visitBound k) (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k)

theorem Ready.formation (ha : Ready a ne) (hm : 1 < m) (b : Concrete.Dist a.Pair) (K : ℕ) :
    iter k (a.switchAt ne hv hc b .formation).diff (K-k) [] = F k K (delta a ne b) := by
  rw [funext (a.diff ne hm hv hc b .formation)]
  exact Compressed.formation hm (ha.selected b false) (ha.selected b true) k (K-k)

theorem Ready.visit (ha : Ready a ne) (hm : 1 < m) (b : Concrete.Dist a.Pair) (K : ℕ) :
    iter k (a.switchAt ne hv hc b .firstVisit).diff (K-k) [] = J k K (delta a ne b) := by
  rw [funext (a.diff ne hm hv hc b .firstVisit)]
  exact first_visit hm (ha.selected b false) (ha.selected b true) k (K-k)

end Upper

/-- No word probabilities are clipped. K is the height, not the number of levels. -/
def total (b : Populations) (K : ℕ) : ℝ :=
  fixed K + (b63 + (plainCost b.base [] + dot 5 (K-5) (plainCost b.base)))/64 +
  scale5 * (J 5 K (price5 b true) - dot 5 (K-5) (price5 b false)) +
  (y/128 * F 6 K (delta layer5 sealed5 b.guard6) +
   q7/256 * F 7 K (delta layer6 sealed6 b.guard7) +
   q8/512 * F 8 K (delta layer7 sealed7 b.guard8)) +
  (scale6*accept6 * J 6 K (delta layer5 sealed5 b.first6) +
   scale7 * J 7 K (delta layer6 sealed6 b.first7) +
   scale8 * J 8 K (delta layer7 sealed7 b.first8))

theorem eight (b : Populations) (K : ℕ) :
    b.kernels.series.sum K = total b K := by
  rw [Sequences.sum, ordinary5, first5_price]
  have a := ready5.formation (k := 6) (by decide) (by norm_num [finishBound]) (by decide) b.guard6 K
  have c := ready6.formation (k := 7) (by decide) (by norm_num [finishBound]) (by decide) b.guard7 K
  have e := ready7.formation (k := 8) (by decide) (by norm_num [finishBound]) (by decide) b.guard8 K
  have h := ready5.visit (k := 6) (by decide) (by norm_num [finishBound]) (by decide) b.first6 K
  have i := ready6.visit (k := 7) (by decide) (by norm_num [finishBound]) (by decide) b.first7 K
  have j := ready7.visit (k := 8) (by decide) (by norm_num [finishBound]) (by decide) b.first8 K
  unfold total
  rw [← a, ← c, ← e, ← h, ← i, ← j]
  rfl

theorem truncation (K : ℕ) (hK : 50 ≤ K) :
    |coefficient - total populations K| ≤ ((K:ℝ)+168)/2^K := by
  rw [← eight]
  exact coefficient_error K hK

/- Price transfer in Section 6.3. The price includes completion.
   An offset for a test already paid has no effect on any triple. -/
namespace Rows

abbrev Triple := ℝ × ℝ × ℝ
def v (f : Price) (i : ℕ) : Triple := (X f i, Y f i, Z f i)
def mix (r : ℝ) (a b : Triple) : Triple :=
  (r*a.1+(1-r)*b.1, r*a.2.1+(1-r)*b.2.1, r*a.2.2+(1-r)*b.2.2)

theorem v_low (f : Price) (i : ℕ) : v f (i+1) = v (prefixPrice L f) i := by
  obtain ⟨a,b,c⟩ := shift_low f i
  rw [v,v,a,b,c]

theorem v_shift (f : Price) (b : ℝ) (i : ℕ) :
    v (fun w => b + f w) i = v f i := by
  simp only [v,X,Y,Z,repeatFee,add_sub_add_left_eq_sub]

theorem v_mix (f g : Price) (r : ℝ) (i : ℕ) :
    v (fun w => r*f w+(1-r)*g w) i = mix r (v f i) (v g i) := by
  simp only [v,X,Y,Z,repeatFee,mix,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

def direct (m : ℕ) (f g : Price) : Price := fun w => cost m w (D false) f g
def unknown (m : ℕ) (f g : Price) : Price := fun w => cost m w U f g
def r (m : ℕ) := (Prob.reciprocal (2*m+1)).val

theorem cost_nil (m : ℕ) (t : Mark) (f g : Price) : cost m [] t f g = f [] + g [] := by
  rw [cost]

theorem direct_zero (m : ℕ) (f g : Price) :
    v (direct m f g) 0 = ((1-r m)*X f 0+r m*(1+Y f 0), 1+Y f 0, 1+Z f 0) := by
  simp only [v,X,Y,Z,repeatFee,direct,show lows 0 = [] by rfl,show lows 1 = [L] by rfl,
    List.nil_append,ordinaryL,ordinaryH,cost_nil,Prob.combine,r,prefixPrice,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem direct_succ (m : ℕ) (f g : Price) (i : ℕ) :
    v (direct m f g) (i+1) =
      mix (r m) (v (prefixPrice H (direct m f g)) i)
        (v (unknown m (prefixPrice L f) g) i) := by
  have e : prefixPrice L (direct m f g) = fun w =>
      r m * prefixPrice H (direct m f g) w + (1-r m) * unknown m (prefixPrice L f) g w := by
    funext w
    unfold prefixPrice direct unknown
    rw [ordinaryL,ordinaryH]
    rfl
  rw [v_low,e,v_mix]

theorem unknown_zero (m : ℕ) (f g : Price) :
    v (unknown m f g) 0 = mix (1/2) (v (direct m f g) 0) (v (direct m g f) 0) + (1,1,0) := by
  simp only [v,X,Y,Z,repeatFee,direct,unknown,show lows 0 = [] by rfl,show lows 1 = [L] by rfl,
    List.nil_append,unknownCost,cost_nil,Prob.combine,Prob.half,Prob.reciprocal,Nat.cast_ofNat,
    mix,Prod.mk_add_mk,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem unknown_succ (m : ℕ) (f g : Price) (i : ℕ) :
    v (unknown m f g) (i+1) =
      mix (1/2) (v (direct m f g) (i+1)) (v (direct m g f) (i+1)) := by
  have e : prefixPrice L (unknown m f g) = fun w =>
      1 + (1/2 * prefixPrice L (direct m f g) w + (1-1/2) * prefixPrice L (direct m g f) w) := by
    funext w
    simp only [prefixPrice,direct,unknown,unknownCost,Prob.combine,Prob.half,Prob.reciprocal,
      Nat.cast_ofNat]
  rw [v_low,e,v_shift,v_mix,v_low (direct m f g),v_low (direct m g f)]

/-- The open side is f, even when the winning physical side is g. -/
def guarded (m : ℕ) (i : Bool) (f g : Price) : Price :=
  fun w => side i m w (E i) f g

def opened (m : ℕ) (f : Price) : Price :=
  fun w => ((m:ℝ)*f (L::w) - f (H::w))/((m:ℝ)-1)

def returned (m : ℕ) (i : Bool) (f g : Price) : Price :=
  if i then direct m g (prefixPrice L f) else direct m (opened m f) g

theorem eval_open (m : ℕ) (b : Guard.Law Word) (f : Price) :
    eval b (opened m f) =
      ((m:ℝ)*eval b (prefixPrice L f) - eval b (prefixPrice H f))/((m:ℝ)-1) := by
  induction b with
  | nil => simp
  | cons h b ih =>
    obtain ⟨r,a⟩ := h
    simp only [eval_cons,ih]
    simp only [opened,prefixPrice]
    ring

theorem open_direct {m : ℕ} (hm : 1 < m) (f g : Price) (w : Word) :
    direct m (opened m f) g w =
    ((m:ℝ)*direct m (prefixPrice L f) g w - direct m (prefixPrice H f) g w)/((m:ℝ)-1) := by
  have pos : 1 < (m:ℝ) := by exact_mod_cast hm
  have nz : (m:ℝ)-1 ≠ 0 := by linarith
  simp only [direct,separate,eval_open]
  field_simp
  ring

theorem guard_low {m : ℕ} (hm : 1 < m) (i : Bool) (f g : Price) :
    prefixPrice L (guarded m i f g) = fun w =>
      q m * returned m i f g w + (1-q m) * (-1/2 + prefixPrice H (guarded m i f g) w) := by
  funext w
  change side i m (L::w) (E i) f g = _ + _ * (-1/2 + side i m (H::w) (E i) f g)
  rw [guardL hm,guard_slots hm,guardH]
  cases i
  · simp only [returned,Bool.false_eq_true,ite_false,side,Guard.lower,bit,zero_div,sub_zero,mul_one]
    rw [open_direct hm]
    unfold direct
    ring
  · simp only [returned,ite_true,side,Guard.lower,bit,direct]
    have pos : 1 < (m:ℝ) := by exact_mod_cast hm
    have nz : (m:ℝ)-1 ≠ 0 := by linarith
    have nz' : (m:ℝ) ≠ 0 := by linarith
    field_simp
    ring

def d (m : ℕ) (i : Bool) (f : Price) :=
  if i then X f 0 else ((m:ℝ)*X f 0-Y f 0)/((m:ℝ)-1)

theorem returned_zero {m : ℕ} (hm : 1 < m) (i : Bool) (f g : Price) :
    returned m i f g [] = d m i f + (f [] + g []) := by
  cases i <;> simp only [returned,d,direct,cost_nil,Bool.false_eq_true,ite_true,ite_false,
      opened,prefixPrice,X,Y,show lows 0 = [] by rfl,show lows 1 = [L] by rfl, List.nil_append]
  · have pos : 1 < (m:ℝ) := by exact_mod_cast hm
    have nz : (m:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  · ring

theorem guard_empty (m : ℕ) (i : Bool) (f g : Price) :
    guarded m i f g [] = f [] + g [] := by
  cases i <;> simp [guarded,side,cost_nil,add_comm]

theorem guard_high (m : ℕ) (i : Bool) (f g : Price) (w : Word) :
    guarded m i f g (H::w) = 1 + bit i + guarded m i (prefixPrice H f) g w := guardH _ _ _ _ _

theorem guard_zero {m : ℕ} (hm : 1 < m) (i : Bool) (f g : Price) :
    v (guarded m i f g) 0 =
      (q m*d m i f+(1-q m)*(Y f 0+1/2+bit i), 1+bit i+Y f 0, 1+bit i+Z f 0) := by
  have h := congrFun (guard_low hm i f g) []
  dsimp only [prefixPrice] at h
  simp only [v,X,Y,Z,repeatFee,show lows 0 = [] by rfl,show lows 1 = [L] by rfl,List.nil_append,
    h,returned_zero hm,guard_high,guard_empty,prefixPrice,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem guard_succ {m : ℕ} (hm : 1 < m) (i : Bool) (f g : Price) (j : ℕ) :
    v (guarded m i f g) (j+1) =
      mix (q m) (v (returned m i f g) j) (v (prefixPrice H (guarded m i f g)) j) := by
  rw [v_low,guard_low hm,v_mix,v_shift]

theorem v_opened (m : ℕ) (f : Price) (i : ℕ) :
    v (opened m f) i =
      (((m:ℝ)*X f (i+1)-X (prefixPrice H f) i)/((m:ℝ)-1),
       ((m:ℝ)*Y f (i+1)-Y (prefixPrice H f) i)/((m:ℝ)-1),
       ((m:ℝ)*Z f (i+1)-Z (prefixPrice H f) i)/((m:ℝ)-1)) := by
  simp only [v,X,Y,Z,repeatFee,opened,lows_cons,prefixPrice,List.cons_append,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem v_change (m : ℕ) (f g : Price) (i : ℕ) :
    let a := ((m:ℝ)-1)/(2*(m:ℝ)-1)
    let b := (m:ℝ)/(2*(m:ℝ)-1)
    v (fun w => Guard.change m w f g) i =
      a • v (guarded m false f g) i + b • v (guarded m true g f) i - v (direct m f g) i := by
  simp only [Guard.change,Regroup.guardDelta,guarded,direct,side,Bool.false_eq_true,
    ite_true,ite_false,v,X,Y,Z,repeatFee,Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,
    smul_eq_mul,Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end Rows

/- The price adjustment when a 31-key child has a pending fill.
   Compare the true Q with a prepaid child fill in U. -/
namespace Pending
open Count

def actual (p : P31) (y : S31) : Price := run5.quote (owed p y)
def prepaid (p : P31) (y : S31) : Price := fun w =>
  (thirtyOne.clear true p).price (fun x => run5.quote (loose x y) w)

theorem empty (p : P31) (y : S31) : actual p y [] = prepaid p y [] := by
  have e (x : layer5.S) : run5.quote x [] = unsealed.finish x := High.price0 x
  simp only [actual,prepaid,e,Truncation.Concrete.Step.price]
  change (thirtyOne.clear true p).fee + (thirtyOne.clear true p).out.eval thirtyOne.finish +
      thirtyOne.finish y = (thirtyOne.clear true p).fee +
      (thirtyOne.clear true p).out.eval (fun x => thirtyOne.finish x + thirtyOne.finish y)
  rw [Dist.add,Dist.const,add_assoc]

theorem low (p : P31) (y : S31) (w : Word) :
    actual p y (L::w) = prepaid p y (L::w) + (1/62-1/63) := by
  have h (x : S31) : run5.quote (loose x y) (L::w) = Serial.avg w y x := Serial.both w x y
  unfold actual prepaid
  rw [funext h]
  exact Serial.pending w p y

theorem law31 : Erase.Law thirtyOne := Erase.liftLaw Roll.law15 (by decide)

def skeleton (p : P31) : S31 := .inl (.d p.1 p.2)
def steady (p : P31) :=
  (thirtyOne.pendingH true p).out.eval (fun z => (thirtyOne.pendingH true z).fee)

theorem wait_one (p : P31) :
    Serial.wait 1 p - Serial.wait 0 p = steady p := by
  have h := law31.dueFee true (Serial.read 0) p
  rw [Dist.sub] at h
  change (thirtyOne.pendingH true p).fee +
    (thirtyOne.pendingH true p).out.eval (fun z => (thirtyOne.clear true z).price (Serial.read 0)) -
    (thirtyOne.clear true p).price (Serial.read 0) = _
  unfold steady
  linarith only [h]

theorem wait_two (p : P31) :
    Serial.wait 2 p - Serial.wait 1 p = steady p := by
  let t := thirtyOne.pendingH true p
  change t.fee + t.out.eval (Serial.wait 1) - (t.fee + t.out.eval (Serial.wait 0)) = _
  rw [add_sub_add_left_eq_sub, ← Dist.sub,funext wait_one]
  exact Erase.FixedMean.twice (law31.waits true) (fun z => (thirtyOne.pendingH true z).fee) p

theorem repeated (x : S31) :
    Serial.inc x = (thirtyOne.high true x).out.eval (fun z => (thirtyOne.high true z).fee) := by
  let t := thirtyOne.high true x
  let f := Serial.read 0
  have h := Erase.FixedMean.twice (law31.whole true) f x
  change t.fee + t.out.eval (fun z => (thirtyOne.high true z).fee +
    (thirtyOne.high true z).out.eval f) - (t.fee + t.out.eval f) = _
  rw [Dist.add,h]
  unfold t
  ring

theorem inc (p : P31) : Serial.inc (skeleton p) = steady p := by
  rw [repeated]
  rfl

theorem initial (p : P31) (y : S31) :
    Rows.v (actual p y) 0 =
      (X (prepaid p y) 0 + 1/62 - 1/63,
       1 + Serial.inc (skeleton p), 1 + Serial.inc (skeleton p)) := by
  have z : actual p y [] = (0:ℕ) + Serial.wait 0 p + Serial.read 0 y := Serial.wait_value 0 p y
  have o : actual p y [H] = (1:ℕ) + Serial.wait 1 p + Serial.read 0 y := Serial.wait_value 1 p y
  have t : actual p y [H,H] = (2:ℕ) + Serial.wait 2 p + Serial.read 0 y := Serial.wait_value 2 p y
  push_cast at z o t
  simp only [Rows.v,X,Y,Z,repeatFee,show lows 0 = [] by rfl,show lows 1 = [L] by rfl,
    List.nil_append,Prod.mk.injEq,inc]
  refine ⟨?_,?_,?_⟩
  · rw [low, empty]
    ring
  · linarith only [o,z,wait_one p]
  · linarith only [t,o,wait_two p]

theorem later (p : P31) (y : S31) (i : ℕ) :
    Rows.v (actual p y) (i+1) = Rows.v (prepaid p y) (i+1) := by
  simp only [Rows.v,X,Y,Z,repeatFee,lows_cons,List.cons_append,low,
    add_sub_add_right_eq_sub]

end Pending

end
end HeapBounds.Compressed

#print axioms HeapBounds.LowVisits.route_P
#print axioms HeapBounds.LowVisits.route_E
#print axioms HeapBounds.LowVisits.route_T
#print axioms HeapBounds.LowVisits.route_T_product
#print axioms HeapBounds.LowVisits.step_P
#print axioms HeapBounds.LowVisits.step_E
#print axioms HeapBounds.LowVisits.step_T
#print axioms HeapBounds.LowVisits.low_product

#print axioms HeapBounds.Compressed.boundary
#print axioms HeapBounds.Compressed.parent
#print axioms HeapBounds.Compressed.change_erase
#print axioms HeapBounds.Compressed.change_empty
#print axioms HeapBounds.Compressed.shift_low
#print axioms HeapBounds.Compressed.shift_high_zero
#print axioms HeapBounds.Compressed.shift_high_succ
#print axioms HeapBounds.Compressed.pointwise
#print axioms HeapBounds.Compressed.P_coefficients
#print axioms HeapBounds.Compressed.E_coefficients
#print axioms HeapBounds.Compressed.T_coefficients
#print axioms HeapBounds.Compressed.low_tail
#print axioms HeapBounds.Compressed.routed
#print axioms HeapBounds.Compressed.formation
#print axioms HeapBounds.Compressed.first_visit
#print axioms HeapBounds.Compressed.ordinary5
#print axioms HeapBounds.Compressed.first5_price
#print axioms HeapBounds.Compressed.ready5
#print axioms HeapBounds.Compressed.ready6
#print axioms HeapBounds.Compressed.ready7
#print axioms HeapBounds.Compressed.eight
#print axioms HeapBounds.Compressed.truncation
#print axioms HeapBounds.Compressed.Rows.direct_zero
#print axioms HeapBounds.Compressed.Rows.direct_succ
#print axioms HeapBounds.Compressed.Rows.unknown_zero
#print axioms HeapBounds.Compressed.Rows.unknown_succ
#print axioms HeapBounds.Compressed.Rows.guard_zero
#print axioms HeapBounds.Compressed.Rows.guard_succ
#print axioms HeapBounds.Compressed.Rows.v_opened
#print axioms HeapBounds.Compressed.Rows.v_change
#print axioms HeapBounds.Compressed.Pending.initial
#print axioms HeapBounds.Compressed.Pending.later
