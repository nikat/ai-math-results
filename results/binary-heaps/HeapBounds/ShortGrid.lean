import HeapBounds.Compression
import HeapBounds.AdaptiveConstruction
import HeapBounds.CoefficientError
import HeapBounds.NavLength
import HeapBounds.NavPotential
import HeapBounds.NavFixed
import HeapBounds.EraseLaw
import HeapBounds.CloseTwin

/-! Amortize the cost of clearing deferred comparisons. -/
namespace HeapBounds.Amortized
open Truncation Concrete Concrete.Count.Erase
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

def Rise (x y b : ℝ) : Prop := y ∈ Set.Icc x (x+b)

namespace Rise
variable {x y z b c t : ℝ}

theorem mix (p : Prob) (h : Rise x y b) (g : Rise x z b) :
    Rise x (p.combine y z) b := p.combine_bounds h g

theorem widen (h : Rise x y b) (hc : b ≤ c) : Rise x y c :=
  ⟨h.1, h.2.trans (add_le_add le_rfl hc)⟩

theorem move (h : Rise x y b) (t : ℝ) : Rise (x+t) (y+t) b :=
  ⟨add_le_add h.1 le_rfl,by linarith only [h.2]⟩

theorem pay (h : Rise x y b) (ht : 0 ≤ t) (hc : b+t ≤ c) : Rise x (y+t) c :=
  ⟨by linarith only [h.1,ht],by linarith only [h.2,hc]⟩

theorem integrate {S : Type} (d : Concrete.Dist S) {f g : S → ℝ}
    (h : ∀ x, Rise (f x) (g x) b) : Rise (d.eval f) (d.eval g) b := by
  have a : ∀ x, g x - f x ∈ Set.Icc 0 b :=
    fun x => ⟨by linarith only [(h x).1],by linarith only [(h x).2]⟩
  have q := d.bounds a
  rw [d.sub] at q
  exact ⟨by linarith only [q.1],by linarith only [q.2]⟩
end Rise

variable {n v c p : ℕ} {a : Level n v c p} {b : ℝ}

def reserve (a : Level n v c p) (d : Bool) : a.S ⊕ a.Pending → ℝ
  | .inl x => a.finish x
  | .inr x => (a.clear d x).price a.finish

structure Budget (a : Level n v c p) (b : ℝ) : Prop where
  j : ∀ d x, Rise (a.finish (.inl x))
    ((a.J d x).price fun z => a.finish (.inl z)) (b-1)
  k : ∀ d x, Rise (a.finish (.inl x)) ((a.K d x).price a.finish) b
  h : ∀ d x, Rise (a.finish (.inr x)) ((a.H d x).price a.finish) b
  l : ∀ d e x, Rise (a.finish (.inr x)) ((a.L d x).price (reserve a e)) b

theorem initial : Budget triple 3 where
  j d x := by change Rise 0 (0+(↑(1:ℕ))+0) (3-1); norm_num [Rise]
  k d x := by change Rise 0 (0+(↑(1:ℕ))+0) 3; norm_num [Rise]
  h d x := by
    cases d
    · change Rise 0 (0+↑(3:ℕ)+0) 3
      norm_num [Rise]
    · change Rise 0 (0+↑(2:ℕ)+0) 3
      norm_num [Rise]
  l d e x := by
    cases d
    · change Rise 0 ((Prob.reciprocal 3).combine (0+↑(3:ℕ)) (0+↑(2:ℕ)) +
        (Prob.reciprocal 3).combine 0 0) 3
      norm_num [Rise,Prob.reciprocal,Prob.combine]
    · change Rise 0 (0+3/2+((Prob.reciprocal 3).combine (0+↑(1:ℕ)) (0+↑(1:ℕ)) +
        (Prob.reciprocal 3).combine 0 0)) 3
      norm_num [Rise,Prob.reciprocal,Prob.combine]

theorem price_add {S : Type} {u : ℕ} (x : Step S u) (f : S → ℝ) (z : ℝ) :
    x.price (fun s => f s + z) = x.price f + z := by
  rw [Step.price,Step.price,Dist.add,Dist.const,add_assoc]

namespace Budget
theorem known (u : Budget a b) (d : Bool) (x : a.Known) :
    Rise (a.finish (.inl x)) ((a.knownH d x).price a.finish) b := by
  rw [Level.knownH,Step.tests_price,Step.map_price,Nat.cast_one]
  exact (u.j d x).pay (by norm_num) (by linarith)

theorem high (u : Budget a b) (d : Bool) (x : a.S) :
    Rise (a.finish x) ((a.high d x).price a.finish) b := by
  cases x with
  | inl x => exact u.known d x
  | inr x => exact u.h d x

theorem low (u : Budget a b) (d e : Bool) (x : a.S) :
    Rise (a.finish x) ((a.low d x).price (reserve a e)) b := by
  cases x with
  | inl x =>
    change Rise _ ((a.knownL d x).price a.finish) _
    rw [Level.knownL,Step.mix_price,Step.lift_price]
    exact Rise.mix _ (u.known d x) (u.k d x)
  | inr x => exact u.l d e x

theorem ret (u : Budget a b) (d : Bool) (x y : a.S) :
    Rise (a.finish x + a.finish y)
      ((a.low d x).price fun s => a.finishNext (a.returned y s)) b := by
  have e (s : a.S ⊕ a.Pending) : a.finishNext (a.returned y s) =
      reserve a (Level.delayAtQ n) s + a.finish y := by cases s <;> rfl
  rw [funext e,price_add]
  exact (u.low _ _ _).move _

theorem nextJ (u : Budget a b) (d : Bool) (x : a.Directed) :
    Rise (a.finishNext (.inl x)) ((a.j d x).price fun z => a.finishNext (.inl z)) (b+2-1) := by
  cases x with
  | d x y =>
    rw [Level.j,Step.lift_price,Step.map_price]
    simp only [Level.finishNext,price_add]
    exact ((u.high _ _).move _).widen (by linarith)
  | e i x y =>
    rw [Level.j,Step.lift_price,Step.tests_price,Step.map_price]
    simp only [Level.finishNext,price_add]
    exact ((u.j _ _).move _).pay (by positivity) (by cases i <;> norm_num [Level.bit] <;> linarith)

theorem nextK (u : Budget a b) (d : Bool) (x : a.Directed) :
    Rise (a.finishNext (.inl x)) ((a.k d x).price a.finishNext) (b+2) := by
  cases x with
  | d x y =>
    rw [Level.k,Step.lift_price,Step.map_price]
    exact (u.ret _ _ _).widen (by linarith)
  | e i x y =>
    have low : Rise (a.finish (.inl x)+a.finish y)
        ((a.K d x).price (fun z => a.finishNext (a.guardOut i y z))) (b+2) := by
      have e (z : a.S) : a.finishNext (a.guardOut i y z) = a.finish z + a.finish y := by
        cases i <;> simp [Level.guardOut,Level.dir,Level.finishNext,add_comm]
      rw [funext e,price_add]
      exact ((u.k _ _).move _).widen (by linarith)
    simp only [Level.k,Step.mix_price,Step.map_price]
    apply Rise.mix
    · exact (u.nextJ _ _).widen (by linarith)
    split
    · rw [Step.mix_price]
      apply Rise.mix
      · rw [Step.lift_price,Step.tests_price,Step.map_price]
        simp only [Level.dir,Level.finishNext,Nat.cast_one]
        have e (z : a.Known) : a.finish y + a.finish (.inl z) =
            a.finish (.inl z) + a.finish y := by ring
        rw [funext e,price_add]
        exact ((u.j _ _).move _).pay (by norm_num) (by linarith)
      · exact low
    · exact low

theorem refill (u : Budget a b) (d : Bool) (x y : a.S) :
    Rise (a.finish x + a.finish y) ((a.refill d (x,y)).price a.finishNext) b := by
  rw [Level.refill,Step.mix_price,Step.map_price,Step.map_price]
  apply Rise.mix
  · simp only [Level.dir,Level.finishNext,price_add]
    exact (u.high _ _).move _
  · exact u.ret _ _ _

theorem order (u : Budget a b) (d : Bool) (x y : a.S) :
    Rise (a.finish x + a.finish y) ((a.orderedL d x y).price a.finishNext) (b+1) := by
  rw [Level.orderedL,Step.mix_price,Step.tests_price,Step.map_price,Step.lift_price,Step.map_price]
  apply Rise.mix
  · simp only [Level.dir,Level.finishNext,price_add,Nat.cast_one]
    exact ((u.high _ _).move _).pay (by norm_num) le_rfl
  · exact (u.ret _ _ _).widen (by linarith)

def Waiting (a : Level n v c p) (b : ℝ) := ∀ d x, Rise
    ((a.clear d x).price a.finish)
    ((a.pendingH d x).price fun s => (a.clear d s).price a.finish) b

/-- When another high visit reaches a deferred state, its amortized fee equals
    the expected fee of a repeated high visit. -/
theorem wait (law : Law a) : Waiting a ↑(v+1) := by
  intro d x
  have h := law.dueFee d a.finish x
  rw [Dist.sub] at h
  have q := (a.pendingH d x).out.bounds (fun z => (a.pendingH d z).cap)
  change Rise _ ((a.pendingH d x).fee + (a.pendingH d x).out.eval (fun s => (a.clear d s).price a.finish)) _
  exact ⟨by linarith only [h,q.1],by linarith only [h,q.2]⟩

theorem nextH (u : Budget a b) (w : Waiting a b) (d : Bool) (x : a.Plain) :
    Rise (a.finishNext (.inr x)) ((a.h d x).price a.finishNext) (b+2) := by
  cases x with
  | u x y =>
    simp only [Level.h,Step.mix_price,Step.tests_price,Step.map_price,Level.dir,
      Level.finishNext,price_add,Nat.cast_ofNat]
    apply Rise.mix
    · exact ((u.high _ _).move _).pay (by norm_num) le_rfl
    · rw [add_comm (a.finish x)]
      exact ((u.high _ _).move _).pay (by norm_num) le_rfl
  | q x y =>
    simp only [Level.h,Step.lift_price,Step.tests_price,Step.map_price,
      Level.finishNext,price_add,Nat.cast_one]
    exact ((w _ _).move _).pay (by norm_num) (by linarith)

theorem nextL (u : Budget a b) (hp : p ≤ v+1) (d e : Bool) (x : a.Plain) :
    Rise (a.finishNext (.inr x))
      ((a.l hp d x).price (reserve (a.next hp) e)) (b+2) := by
  cases x with
  | u x y =>
    erw [Level.l,Step.tests_price,Step.map_price,Step.mix_price,Nat.cast_one]
    apply Rise.pay (b := b+1) _ (by norm_num) (by linarith)
    apply Rise.mix
    · exact u.order _ _ _
    · rw [Level.finishNext,add_comm (a.finish x)]
      exact u.order _ _ _
  | q x y =>
    let t := a.clear (Level.delayAtQ n) x
    let f := fun z => (a.refill e (z,y)).price a.finishNext
    let g := fun z => (a.refill e (y,z)).price a.finishNext
    have aux (k : a.S → ℝ) (h : ∀ z, Rise (a.finish z + a.finish y) (k z) b) :
        Rise (t.price a.finish + a.finish y) (t.price k) b := by
      have s := Rise.integrate t.out h
      rw [Dist.add,Dist.const] at s
      simp only [Step.price]
      exact ⟨by linarith only [s.1],by linarith only [s.2]⟩
    have lo := aux f (fun z => u.refill e z y)
    have hi := aux g (by intro z; rw [add_comm]; exact u.refill e y z)
    let r := 1+(Prob.reciprocal (2*n)).val
    have h := (Prob.reciprocal (2*n)).ok
    have h' := (Rise.mix Prob.half lo hi).pay (t := r) (c := b+2)
      (by unfold r; linarith only [h.1]) (by unfold r; linarith only [h.2])
    change Rise (t.price a.finish + a.finish y)
      (Prob.half.combine t.fee t.fee + r + Prob.half.combine (t.out.eval f) (t.out.eval g)) _
    rw [show Prob.half.combine t.fee t.fee + r + Prob.half.combine (t.out.eval f) (t.out.eval g) =
        Prob.half.combine (t.price f) (t.price g) + r by unfold Step.price Prob.combine; ring]
    exact h'

theorem advance (u : Budget a b) (w : Waiting a b) (hp : p ≤ v+1) :
    Budget (a.next hp) (b+2) where
  j := u.nextJ
  k := u.nextK
  h := u.nextH w
  l := u.nextL hp

theorem grow (u : Budget a ↑(v+1)) (h : Law a) (hp : p ≤ v+1) :
    Budget (a.next hp) (↑(v+2+1)) := by
  rw [show (↑(v+2+1) : ℝ) = ↑(v+1)+2 by push_cast; ring]
  exact u.advance (wait h) hp

/-- Closing every outgoing vacancy immediately spends the price that was
    reserved for it, so the budget at the boundary remains unchanged. -/
theorem closeBoundary (u : Budget a b) : Budget a.sealBoundary b where
  j := u.j
  k := u.k
  h := u.h
  l d _ x := by
    change Rise (a.finish (.inr x)) (((a.L d x).bind a.resolve).price a.finish) b
    rw [Step.bind_price]
    have h (s : a.S ⊕ a.Pending) : (a.resolve s).price a.finish = reserve a true s := by
      cases s with
      | inl z => exact zero_add _
      | inr z => rfl
    rw [funext h]
    exact u.l _ _ _

theorem upper (u : Budget a b) (ne : IsEmpty a.Pending) (hp : p ≤ v+1) :
    Budget (a.upper ne) (b+2) where
  j := u.nextJ
  k := u.nextK
  h := u.nextH (fun _ x => (ne.false x).elim)
  l d e x := by
    cases x with
    | u x y => exact u.nextL hp d e (.u x y)
    | q x y => exact (ne.false x).elim

end Budget

theorem cost5 : Budget layer5 11 := by
  have a : Budget seven ↑(4+1:ℕ) :=
    Budget.grow (a := triple) (by norm_num; exact initial) base (by decide)
  have c : Law seven := liftLaw base (by decide)
  have x : Budget fifteen ↑(6+1:ℕ) := a.grow c (by decide)
  have d : Law fifteen := liftLaw c (by decide)
  have y : Budget thirtyOne ↑(8+1:ℕ) := x.grow d (by decide)
  have e : Law thirtyOne := liftLaw d (by decide)
  have z : Budget unsealed ↑(10+1:ℕ) := y.grow e (by decide)
  norm_num at z
  exact z.closeBoundary

theorem cost6 : Budget layer6 13 := by
  have h := cost5.upper ⟨fun x => Empty.elim x⟩ (by decide)
  norm_num at h
  exact h

theorem cost7 : Budget layer7 15 := by
  have h := cost6.upper ⟨fun x => Empty.elim x⟩ (by decide)
  norm_num at h
  exact h

theorem cost8 : Budget layer8 17 := by
  have h := cost7.upper ⟨fun x => Empty.elim x⟩ (by decide)
  norm_num at h
  exact h

variable {S : Type} {m f : ℕ} {M : Machine S m f}

def Bound (M : Machine S m f) (b : ℝ) :=
  ∀ (d : Bool) (x : S), Rise (M.finish x) ((M.run d x).price M.finish) b

theorem Budget.machine (u : Budget a b) (ne : IsEmpty a.Pending) :
    Bound (a.machine ne) b := by
  intro d x
  cases d
  · let cl := Sum.elim (id : a.S → a.S) (fun z => (ne.false z).elim)
    change Rise _ ((a.low true x).price fun s => a.finish (cl s)) _
    have h (s : a.S ⊕ a.Pending) : a.finish (cl s) = reserve a true s := by
      cases s with
      | inl y => rfl
      | inr y => exact (ne.false y).elim
    rw [funext h]
    exact u.low _ _ _
  · exact u.high true x

theorem Bound.append (u : Bound M b) (w : Guard.Word) (d : Guard.Letter) (x : S) :
    Rise (M.quote x w) (M.quote x (w++[d])) b := by
  induction w generalizing x with
  | nil =>
    simp only [List.nil_append,Machine.price]
    have e (s : S) : M.quote s [] = M.finish s := by
      simp [Machine.quote,Machine.charge,Machine.close]
    rw [e,funext e]
    exact u _ _
  | cons t w ih =>
    rw [List.cons_append,Machine.price,Machine.price]
    have h := Rise.integrate (M.run (letter t) x).out ih
    simp only [Step.price]
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem Bound.quote (u : Bound M b) (w : Guard.Word) (x : S) :
    Rise (M.finish x) (M.quote x w) (w.length*b) := by
  induction w using List.reverseRecOn with
  | nil => simp [Rise,Machine.quote,Machine.charge,Machine.close]
  | append_singleton w d ih =>
    have k := u.append w d x
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.cast_add,
      Nat.cast_one]
    exact ⟨ih.1.trans k.1, by linarith only [ih.2,k.2]⟩

theorem Bound.mean (u : Bound M b) (d : Concrete.Dist S) (w : Guard.Word) :
    Rise (d.eval M.finish) (d.eval fun s => M.quote s w) (w.length*b) :=
  Rise.integrate d (u.quote w)

theorem increment (d : Concrete.Dist layer5.S) (w : Guard.Word) :
    |Guard.Prefix.delta (Boundary.plainCost d) w| ≤ 11 := by
  have u : Bound run5 11 := cost5.machine _
  induction w using List.reverseRecOn with
  | nil => simp [Guard.Prefix.delta]
  | append_singleton w t _ =>
    rw [Guard.Prefix.delta,List.dropLast_concat,Boundary.plainCost,Boundary.plainCost]
    have h := Rise.integrate d (u.append w t)
    exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem Bound.first {k : ℕ} (u : Bound M b) (hv : m ≤ visitBound k)
    (hc : (f:ℝ) ≤ finishBound k) (d : Bool → Concrete.Dist S)
    (same : (d true).eval M.finish = (d false).eval M.finish) (w : Routing.Word) :
    |(M.first hv hc d).diff w| ≤ 1 + w.length * b := by
  have a := u.mean (d true) (letters w)
  have z := u.mean (d false) (letters w)
  have t : Switch.test 1 w ∈ Set.Icc (0:ℝ) 1 := by cases w <;> simp [Switch.test]
  simp only [Switch.diff,Machine.first,Machine.fromLaw_total]
  simp only [same,Rise,Set.mem_Icc,letters,List.length_map] at a z ⊢
  exact abs_le.mpr ⟨by linarith only [a.1,z.2,t.1],by linarith only [a.2,z.1,t.2]⟩

theorem merge {k : ℕ} (ne : IsEmpty a.Pending) (hn : 1 < n)
    (u : Bound (a.joined ne) b) (hv : v+2+1 ≤ visitBound k)
    (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k) (d : Concrete.Dist a.Pair) (w : Routing.Word) :
    |((a.joined ne).merge hv hc (a.form d)).diff w| ≤ 1 + b + w.length*b := by
  have t : Switch.test 0 w = 1 := by cases w <;> simp [Switch.test]
  have pr (j : Bool) :
      ((a.joined ne).formed hv hc (a.form d j)).total w =
        (a.initial d j).eval (fun s => (a.joined ne).quote s (.L :: letters w)) -
          1/((2*n+1:ℕ):ℝ) := by
    rw [Machine.formed_total,a.close_project ne hn,Level.form_cost _ _ hn,
      Level.mixed,a.close_project ne hn]
  have a₁ := u.mean (a.initial d true) (.L :: letters w)
  have a₀ := u.mean (a.initial d false) (.L :: letters w)
  have e : (a.initial d true).eval (a.joined ne).finish =
      (a.initial d false).eval (a.joined ne).finish := a.same_finish d
  simp only [Switch.diff,Machine.merge,t,pr]
  simp only [e,Rise,Set.mem_Icc,letters,List.length_map,List.length_cons,Nat.cast_add,
    Nat.cast_one] at a₁ a₀ ⊢
  exact abs_le.mpr ⟨by linarith only [a₁.1,a₀.2],by linarith only [a₁.2,a₀.1]⟩

end
end HeapBounds.Amortized

#print axioms HeapBounds.Amortized.Budget.advance
#print axioms HeapBounds.Amortized.cost8
#print axioms HeapBounds.Amortized.increment
#print axioms HeapBounds.Amortized.Bound.first
#print axioms HeapBounds.Amortized.merge

/-! An independent improvement of the error bound for the original four rows.
    The numerical inputs remain the archived integers. -/

namespace HeapBounds.ShortGrid
open Filter Topology Truncation Concrete Concrete.Boundary Pricing Routing Routing.Sparse
open Finset Upper.Nav
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Add the four bounds in their original units before any decimal rounding. -/
theorem unrounded :
    15189763059126148053 ≤ 10^19 * coefficient ∧
    10^19 * coefficient ≤ 15189763059445201710 := by
  obtain ⟨r,e⟩ := raw_sequence
  obtain ⟨b,a,p,h,w⟩ := r.complete
  have t := h.sum_limit
  rw [w,e] at t
  rw [tendsto_nhds_unique coefficient_limit.1 t]
  obtain ⟨⟨b₁,b₂⟩,⟨a₁,a₂⟩,⟨g₁,g₂⟩,⟨f₁,f₂⟩⟩ := h.rows
  constructor <;> linarith

def len : Pay := fun w => w.length

theorem length_route (m : ℕ) (w : Word) : route m len w = 1/2 + len w * (1/2) := by
  have e : affine 0 1 0 = len := by funext w; simp [affine,len]
  have h := route_affine m 0 1 0 w
  rw [e] at h
  unfold len at *
  linarith

theorem scale (k d : ℕ) (f : Pay) (r : ℝ) (w : Word) :
    iter k (fun x => f x*r) d w = iter k f d w*r := by
  have line (m : ℕ) (v : Word) (b : Routing.Law) (s : State) :
      scan m v (fun z => b z * r) s = scan m v b s * r := by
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

theorem exact_length (k d : ℕ) : iter k len d [] = 1-1/2^d := by
  induction d generalizing k with
  | zero => simp [iter,len]
  | succ d ih =>
    rw [← advance,funext (length_route _),
      iter_add _ (fun _ => 1/2) (fun w => len w * (1/2)),iter_const,scale,ih,pow_succ]
    ring

def moment (t : List (Word × ℕ)) : ℕ := (t.map fun x => x.2 * x.1.length).sum

theorem moment_perm {s t : List (Word × ℕ)} (h : s.Perm t) :
    moment s = moment t := (h.map (fun x : Word × ℕ => x.2 * x.1.length)).sum_eq

theorem retained_length {k d : ℕ} {m : ℝ} (t : Tally k d m) :
    t.grid.retain (t.observed len) = (moment (sparseRun k d):ℝ)/2^112 := by
  unfold Tally.observed
  rw [grid_retain]
  generalize sparseRun k d = s
  induction s with
  | nil => simp [moment]
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [moment,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,len]
    ring

/-- The exact deficit in expected word length in the units of the tally. -/
def lengthLoss (k d : ℕ) (value : ℕ) : Prop :=
  moment (sparseRun k d) + value + 2^(112-(50-k)) = 2^112

theorem lost_length {k d n : ℕ} {m : ℝ} (t : Tally k d m) (h : lengthLoss k d n) :
    t.grid.value (t.observed len) - t.grid.retain (t.observed len) = (n:ℝ)/2^112 := by
  have e : 2^(112-(50-k)) * (2:ℝ)^(50-k) = 2^112 := by
    rw [← pow_add,show 112-(50-k)+(50-k)=112 by omega]
  unfold lengthLoss at h
  have h' : (moment (sparseRun k d):ℝ) + (n:ℝ) + 2^(112-(50-k)) = 2^112 := by
    exact_mod_cast h
  rw [t.exact,exact_length,retained_length]
  field_simp
  linarith only [e,congrArg (fun x => x * (2:ℝ)^(50-k)) h']

set_option maxHeartbeats 25000000

theorem loss5_14 : lengthLoss 5 14 31047023905174529345603 := by
  rw [lengthLoss,moment_perm (Fast.table5 14)]
  decide +kernel

theorem loss5_13 : lengthLoss 5 13 116819966445710515521534 := by
  rw [lengthLoss,moment_perm (Fast.table5 13)]
  decide +kernel

theorem loss6_13 : lengthLoss 6 13 94723905041404073551820 := by
  rw [lengthLoss,moment_perm (Fast.table6 13)]
  decide +kernel

theorem loss7_13 : lengthLoss 7 13 52485027753867538248750 := by
  rw [lengthLoss,moment_perm (Fast.table7 13)]
  decide +kernel

theorem loss8_13 : lengthLoss 8 13 48513197606874769676465 := by
  rw [lengthLoss,moment_perm (Fast.table8 13)]
  decide +kernel

set_option maxHeartbeats 3500000

/-! A signed tail from the same visit bounds. -/
open Amortized
section Consecutive
variable {S : Type} {v c k s : ℕ} {M : Machine S v c} {b F : ℝ}

theorem lastFee (u : Bound M b) (d : Concrete.Dist S) (w : Word) (x : Bool) :
    Rise (d.eval (fun y => M.quote y (letters w)))
      (d.eval (fun y => M.quote y (letters (w++[x])))) b := by
  simp only [letters,List.map_append,List.map_cons,List.map_nil]
  exact Rise.integrate d (u.append _ _)

theorem lawFee (u : Bound M b) (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ F)
    (d : Concrete.Dist S) (w : Word) (x : Bool) :
    Rise ((M.fromLaw hv hc d).total w) ((M.fromLaw hv hc d).total (w++[x])) b := by
  rw [Machine.fromLaw_total,Machine.fromLaw_total]
  exact lastFee u d w x

theorem formFee (u : Bound M b) (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ F)
    (d : Step S v) (w : Word) (x : Bool) :
    Rise ((M.formed hv hc d).total w) ((M.formed hv hc d).total (w++[x])) b := by
  rw [Machine.formed_total,Machine.formed_total]
  have f := lastFee u d.out w x
  unfold Step.price
  exact ⟨by linarith only [f.1],by linarith only [f.2]⟩

theorem gapFee (t : Switch k s)
    (hi : ∀ w x, Rise (t.after.total w) (t.after.total (w++[x])) b)
    (lo : ∀ w x, Rise (t.before.total w) (t.before.total (w++[x])) b) :
    Routing.Lipschitz t.diff (b+s) := by
  intro w x
  have test : |Switch.test s (w++[x]) - Switch.test s w| ≤ (s:ℝ) := by
    cases w <;> simp [Switch.test,abs_of_nonneg]
  have a := hi w x
  have z := lo w x
  unfold Switch.diff
  rw [abs_le] at test ⊢
  constructor <;> linarith only [a.1,a.2,z.1,z.2,test.1,test.2]

theorem firstFee (u : Bound M b) (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ finishBound k)
    (d : Bool → Concrete.Dist S) :
    Routing.Lipschitz (M.first hv hc d).diff (b+↑(1:ℕ)) :=
  gapFee _ (lawFee u hv hc _) (lawFee u hv hc _)

theorem mergeFee (u : Bound M b) (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ finishBound k)
    (d : Bool → Step S v) :
    Routing.Lipschitz (M.merge hv hc d).diff (b+↑(0:ℕ)) :=
  gapFee _ (formFee u hv hc _) (formFee u hv hc _)

end Consecutive

theorem routed_fee {f : Pay} (h : ∀ w x, Rise (f w) (f (w++[x])) 11) (d : ℕ) :
    iter 5 f (d+1) [] - iter 5 f d [] ∈ Set.Icc (0:ℝ) (11/2^(d+1)) := by
  have lip : Routing.Lipschitz (fun w => f w - len w*(11/2)) (11/2) := by
    intro w x
    have q := h w x
    simp only [len,List.length_append,List.length_cons,List.length_nil,zero_add,
      Nat.cast_add,Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [q.1],by linarith only [q.2]⟩
  have r := abs_le.mp (drift lip 5 d)
  simp only [Inventory.Routed.sub_iter,scale,exact_length,pow_succ,div_eq_mul_inv,mul_inv_rev] at r ⊢
  constructor <;> linarith only [r.1,r.2]

theorem carry_range (d : ℕ) : carry d ∈ Set.Icc (0:ℝ) d := by
  induction d with
  | zero => norm_num [carry]
  | succ d ih =>
    rw [carry_step,Nat.cast_succ]
    have lo := ph_nonneg (2^(d+6)-1)
    have hi : ph (2^(d+6)-1) ≤ 1 := by
      linarith only [ph_pl (2^(d+6)-1),pl_nonneg (2^(d+6)-1)]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hi) (by linarith only [ih.1])
    · exact (mul_le_of_le_one_left (by linarith only [ih.1]) (by linarith only [lo])).trans
        (by linarith only [ih.2])

theorem fixed_range (n : ℕ) (hn : 5 ≤ n) :
    fixedLayer (n+1) ∈ Set.Icc ((n:ℝ)-4) (n-3) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show d+5+1 = d+6 by omega,layer,high]
  have z : (d:ℝ)+2 ≤ 2^(d+7) := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [show d.succ+7 = d+7+1 by omega,pow_succ,Nat.cast_succ]
      linarith only [ih (by omega),Nat.cast_nonneg (α := ℝ) d]
  have hd : 0 < (2:ℝ)^(d+7)-1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have q := carry_range d
  rw [← mul_div_assoc,mul_one,Nat.cast_add,Nat.cast_ofNat]
  have h : carry d / (2^(d+7)-1) ≤ 1 :=
    (div_le_one hd).mpr (by linarith only [q.2,z])
  constructor <;> linarith only [h,div_nonneg q.1 hd.le]

theorem ordinary_step_sharp (p : Populations) (n : ℕ) (hn : 8 ≤ n) :
    p.kernels.series.ordinary (n+1) - p.kernels.series.ordinary n ∈
      Set.Icc (((n:ℝ)-4)/2^(n+2)) ((n+8)/2^(n+2)) := by
  have u : Bound run5 11 := cost5.machine _
  have g := routed_fee (lawFee (k := 5) (F := 51) u (by decide) (by norm_num) p.base) (n-5)
  change iter 5 p.kernels.ordinary.total (n-5+1) [] - iter 5 p.kernels.ordinary.total (n-5) []
    ∈ Set.Icc (0:ℝ) (11/2^(n-5+1)) at g
  have f := fixed_range n (by omega)
  have z : (0:ℝ) < 2^(n+2) := by positivity
  have ph : (2:ℝ)^(n+2) = 2^(n-5+1)*64 := by
    rw [show (64:ℝ) = 2^6 by norm_num, ← pow_add,show n-5+1+6 = n+2 by omega]
  have large := div_le_div_of_nonneg_right g.2 (by norm_num : (0:ℝ) ≤ 64)
  rw [div_div,← ph] at large
  have small := div_nonneg g.1 (by norm_num : (0:ℝ) ≤ 64)
  simp only [Kernels.series,baseSeq]
  rw [show n+1-5 = n-5+1 by omega,add_sub_add_comm,fixed_delta _ (by omega),
    ← sub_div,add_sub_add_left_eq_sub]
  constructor
  · exact (div_le_div_of_nonneg_right f.1 z.le).trans (le_add_of_nonneg_right small)
  · have h := add_le_add (div_le_div_of_nonneg_right f.2 z.le) large
    rw [← add_div] at h
    exact h.trans_eq (by ring)

theorem change_step_sharp {k s n : ℕ} {r b : ℝ} (p : Switch k s)
    (hn : k ≤ n) (hr : 0 ≤ r) (h : Routing.Lipschitz p.diff b) :
    |changeSeq p r (n+1) - changeSeq p r n| ≤ r*b*2^(k+1) / 2^(n+2) := by
  have hd := drift h k (n-k)
  unfold changeSeq
  rw [show n+1-k = n-k+1 by omega, ← mul_sub, abs_mul, abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left hd hr).trans_eq ?_
  rw [show (2:ℝ)^(n+2) = 2^(k+1)*2^(n-k+1) by
    rw [← pow_add,show k+1+(n-k+1) = n+2 by omega]]
  field_simp

theorem total_step (p : Populations) (n : ℕ) (hn : 8 ≤ n) :
    p.kernels.series.sum (n+1) - p.kernels.series.sum n ∈
      Set.Icc (((n:ℝ)-5)/2^(n+2)) ((n+9)/2^(n+2)) := by
  have u₅ : Bound run5 11 := cost5.machine _
  have u₆ : Bound run6 13 := cost6.machine _
  have u₇ : Bound run7 15 := cost7.machine _
  have u₈ : Bound run8 17 := cost8.machine _
  have hy := supply.1
  have hv := supply.2.2.1
  have h7 := supply.2.2.2.1
  have h8 := supply.2.2.2.2.1
  have hw : 0 < w6 := by unfold w6; positivity
  have hw' : 0 < w7 := by unfold w7; positivity
  have h6 : 0 < accept6 := by rw [accept6_exact]; positivity
  have o := ordinary_step_sharp p n hn
  have af := change_step_sharp (n := n) (r := scale5) p.kernels.firstFive (by omega)
    (by unfold scale5; positivity)
    (firstFee (k := 5) u₅ (by decide) (by norm_num [finishBound]) (thirtyOne.initial p.first5))
  have g := add_three
    (change_step_sharp (n := n) (r := y/128) p.kernels.g6 (by omega) (by positivity)
      (mergeFee (k := 6) u₆ (by decide) (by norm_num [finishBound]) (layer5.form p.guard6)))
    (change_step_sharp (n := n) (r := q7/256) p.kernels.g7 (by omega) (by positivity)
      (mergeFee (k := 7) u₇ (by decide) (by norm_num [finishBound]) (layer6.form p.guard7)))
    (change_step_sharp (n := n) (r := q8/512) p.kernels.g8 (by omega) (by positivity)
      (mergeFee (k := 8) u₈ (by decide) (by norm_num [finishBound]) (layer7.form p.guard8)))
  have j := add_three
    (change_step_sharp (n := n) (r := scale6*accept6) p.kernels.j6 (by omega)
      (by unfold scale6; positivity)
      (firstFee (k := 6) u₆ (by decide) (by norm_num [finishBound]) (layer5.initial p.first6)))
    (change_step_sharp (n := n) (r := scale7) p.kernels.j7 (by omega)
      (by unfold scale7; positivity)
      (firstFee (k := 7) u₇ (by decide) (by norm_num [finishBound]) (layer6.initial p.first7)))
    (change_step_sharp (n := n) (r := scale8) p.kernels.j8 (by omega)
      (by unfold scale8; positivity)
      (firstFee (k := 8) u₈ (by decide) (by norm_num [finishBound]) (layer7.initial p.first8)))
  have pos : (0:ℝ) ≤ (2^(n+2) : ℝ)⁻¹ := by positivity
  rw [Sequences.sum,Sequences.sum]
  simp only [Kernels.series] at o ⊢
  norm_num [abs_le,scale5,scale6,scale7,scale8,accept6_exact,q7,q8,w7,w6,v,t,x,y,z]
    at af g j ⊢
  simp only [div_eq_mul_inv] at o af g j ⊢
  constructor <;> linarith only [o.1,o.2,af.1,af.2,g.1,g.2,j.1,j.2,pos]

/-- The exact tail is positive. Its deterministic navigation part accounts
    for the growing term, leaving a width of seven units of 2^(-n). -/
theorem signed_tail (n : ℕ) (hn : 8 ≤ n) :
    coefficient - kernels.series.sum n ∈
      Set.Icc (((n:ℝ)-4)/2^(n+1)) ((n+10)/2^(n+1)) := by
  let a := kernels.series.sum
  let z := fun k : ℕ => ((k:ℝ)+3)/2^(k+1)
  have zero : Tendsto z atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ordinary_tail_zero
    · intro k
      unfold z
      positivity
    · intro k
      unfold z ordinaryTail
      exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have lim : Tendsto (fun k => a k + z k) atTop (𝓝 coefficient) := by
    simpa only [add_zero] using coefficient_limit.1.add zero
  have step (k : ℕ) (hk : n ≤ k) :
      |a (k+1)+z (k+1)-(a k+z k)| ≤ 7/2^(k+1)-7/2^(k+1+1) := by
    have e : a (k+1) - a k ∈ Set.Icc (((k:ℝ)-5)/2^(k+2)) ((k+9)/2^(k+2)) :=
      total_step populations k (hn.trans hk)
    simp only [z,Nat.cast_succ,pow_succ,div_eq_mul_inv,mul_inv_rev] at e ⊢
    exact abs_le.mpr ⟨by linarith only [e.1],by linarith only [e.2]⟩
  have h := abs_le.mp (limit_drift (T := fun k => 7/2^(k+1)) lim (fun _ _ => by positivity) step)
  simp only [z,a,div_eq_mul_inv] at h ⊢
  constructor <;> linarith only [h.1,h.2]

/-- An affine envelope prices the missing length and mass separately. -/
theorem affine_loss {k d n : ℕ} {m c v : ℝ}
    (t : Tally k d m) (hn : lengthLoss k d n) (f : Pay)
    (h : ∀ w, |f w| ≤ c + len w * v) :
    |iter k f (50-k) [] - t.grid.retain (t.observed f)| ≤ (m*c + n*v) / 2^112 := by
  have power := lost_length t hn
  rw [Grid.loss] at power
  rw [← t.exact,Grid.loss]
  calc
    _ ≤ ∑ i, ((t.grid.full i - t.grid.kept i) * c +
        (t.grid.full i - t.grid.kept i) * t.observed len i * v) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro i _
      have hp := sub_nonneg.mpr (t.grid.lower i)
      rw [abs_mul,abs_of_nonneg hp,mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (h _) hp
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,power,sum_sub_distrib,t.grid.norm,t.grid.deficit]
      ring

end
end HeapBounds.ShortGrid

/-! A correction for the unobserved words using three generating-function
    values. The certificate reuses only prices in the original ledger. -/
namespace HeapBounds.OmittedWords
open Truncation Concrete Concrete.Boundary Pricing Routing Routing.Sparse
open Finset Upper.Nav LowVisits Amortized
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option Elab.async false

def arg (k : ℕ) : ℝ := 1+189/(LowVisits.size k:ℝ)

theorem adjust (k : ℕ) :
    g (LowVisits.size k) (arg k) = arg (k+1) := by
  rw [g_eq,arg,arg]
  field_simp [(size_pos k).ne',(size_pos (k+1)).ne']
  ring

theorem chance (k : ℕ) : ph (LowVisits.size k) = 1/(LowVisits.size (k+1):ℝ) := by
  have h : 1 ≤ (2:ℕ)^(k+1) := Nat.one_le_two_pow
  rw [ph,show 2*LowVisits.size k+1 = LowVisits.size (k+1) by
    unfold LowVisits.size; rw [pow_succ 2 (k+1)]; omega]

theorem step_e (k d : ℕ) :
    2*(LowVisits.size (k+1):ℝ)*iter k lastHigh (d+1) [] =
      1 + ((LowVisits.size (k+1):ℝ)-1)*iter (k+1) lastHigh d [] := by
  have e := step_E k d 1 []
  have a : E 1 = lastHigh := by funext w; simp [E,P]
  have b : P 1 = (fun _ => 1) := by funext w; simp [P]
  dsimp only at e
  rw [show g (LowVisits.size k) 1 = 1 by simp [g], a,b,iter_const,chance] at e
  field_simp [(size_pos (k+1)).ne'] at e
  linarith only [e]

theorem step_p (k d : ℕ) :
    (LowVisits.size (k+1):ℝ)*iter k (P (arg k)) (d+1) [] =
      ((LowVisits.size (k+1):ℝ)+189)*iter (k+1) (P (arg (k+1))) d [] := by
  rw [step_P,adjust,arg]
  field_simp [(size_pos (k+1)).ne']

theorem step_t (k d : ℕ) :
    2*(LowVisits.size (k+1):ℝ)*(189*iter k (T (arg k)) (d+1) []) =
      ((LowVisits.size (k+1):ℝ)+189) *
        (189*iter (k+1) (T (arg (k+1))) d [] + iter (k+1) (P (arg (k+1))) d []) -
        LowVisits.size (k+1) := by
  let q := arg (k+1)
  let s : Pay := fun w => ∑ i ∈ range (w.count false + 1), q^i
  have a : (fun w => (1-q)*s w) = (fun w => 1 - q * P q w) := by
    funext w
    exact geometric q _
  have h := congrArg (fun f => iter (k+1) f d []) a
  rw [iter_scale,Inventory.Routed.sub_iter,iter_const,iter_scale] at h
  have e := step_T k d (arg k) []
  dsimp only at e
  rw [adjust,chance] at e
  change 2 * iter k (T (arg k)) (d+1) [] =
    q * iter (k+1) (T q) d [] +
    1/(LowVisits.size (k+1):ℝ)*iter (k+1) s d [] at e
  have eq : (LowVisits.size (k+1):ℝ)*q = LowVisits.size (k+1)+189 := by
    unfold q arg
    field_simp [(size_pos (k+1)).ne']
  have e' := congrArg (fun x : ℝ => (LowVisits.size (k+1):ℝ) * x) e
  have h' := congrArg (fun x : ℝ => (LowVisits.size (k+1):ℝ) * x) h
  rw [mul_add] at e'
  simp only [← mul_assoc,eq,mul_one_div_cancel (size_pos _).ne',one_mul] at e'
  rw [← mul_assoc,mul_sub,mul_one,eq,mul_sub,← mul_assoc _ q,eq] at h'
  unfold q at e' h'
  linarith only [e',h']

/-- Common denominator, P at the current argument, 189 T there, E at 1. -/
structure Row where
  den : ℤ
  p : ℤ
  t : ℤ
  e : ℤ

def row (k : ℕ) : ℕ → Row
  | 0 => ⟨1,1,0,0⟩
  | d+1 =>
    let r := row (k+1) d
    let n : ℤ := LowVisits.size (k+1)
    ⟨2*n*r.den, 2*(n+189)*r.p,
      (n+189)*(r.t+r.p) - n*r.den, r.den+(n-1)*r.e⟩

theorem exact_row (k d : ℕ) :
    let r := row k d
    (r.den:ℝ) * iter k (P (arg k)) d [] = r.p ∧
    (r.den:ℝ) * (189 * iter k (T (arg k)) d []) = r.t ∧
    (r.den:ℝ) * iter k lastHigh d [] = r.e := by
  induction d generalizing k with
  | zero => simp [row,iter,P,T,lastHigh]
  | succ d ih =>
    obtain ⟨a,b,c⟩ := ih (k+1)
    simp only [row,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_sub,
      Int.cast_one,← a,← b,← c]
    constructor
    · linarith only [congrArg (fun x : ℝ => x * (row (k+1) d).den) (step_p k d)]
    constructor
    · linarith only [congrArg (fun x : ℝ => x * (row (k+1) d).den) (step_t k d)]
    · linarith only [congrArg (fun x : ℝ => x * (row (k+1) d).den) (step_e k d)]

theorem den_pos : 0 < (row 5 45).den := by decide +kernel

def flags : Word → ℕ
  | [] => 0
  | b :: w => if w = [] then (if b then 1 else 0) else flags w

def weightedHigh : Word → ℕ
  | [] => 0
  | false :: w => 4 * weightedHigh w
  | true :: w => 1 + weightedHigh w

def weight (w : Word) := 4^w.count false + 12*weightedHigh w

theorem flags_correct (w : Word) : (flags w:ℝ) = lastHigh w := by
  induction w with
  | nil => simp [flags,lastHigh]
  | cons b w h => simp only [flags,lastHigh,Nat.cast_ite,h,Nat.cast_one,Nat.cast_zero]

theorem weight_correct (w : Word) : (weight w:ℝ) = P 4 w + 12*T 4 w := by
  have t : (weightedHigh w:ℝ) = T 4 w := by
    induction w with
    | nil => simp [weightedHigh,T]
    | cons b w h => cases b <;> simp [weightedHigh,T,h]
  simp only [weight,P,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,t]

abbrev Grid5 := Tally 5 14 massR

def loss (t : Grid5) (f : Pay) :=
  t.grid.value (t.observed f) - t.grid.retain (t.observed f)

def kept (w : Word → ℕ) :=
  ((Fast.report Fast.level5 14).map fun x => x.2*w x.1).sum

theorem get (t : Grid5) (w : Word → ℕ) (f : Pay) (h : ∀ u, (w u:ℝ) = f u) :
    loss t f = iter 5 f 45 [] - (kept w:ℝ)/2^112 := by
  rw [loss,t.exact]
  congr 1
  unfold Tally.observed
  rw [grid_retain,←funext h]
  unfold kept
  rw [← ((Fast.table5 14).map (fun x => x.2*w x.1)).sum_eq]
  generalize sparseRun 5 14 = s
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul]
    ring

def M : ℤ := 7665583772318691064917

set_option maxHeartbeats 25000000 in
theorem test :
    let r := row 5 45
    20 * (2^112 * r.e - r.den * kept flags) ≤ 3 * r.den * M ∧
    8 * (2^112 * (189*r.p+12*r.t) - 189*r.den * kept weight) ≤
      189 * r.den * (3*4^8) * M := by
  decide +kernel

theorem lost (t : Grid5) :
    20 * 2^112 * loss t lastHigh ≤ 3*massR ∧
    8 * 2^112 * loss t (fun w => P 4 w + 12*T 4 w) ≤ 3*4^8*massR := by
  let r := row 5 45
  have h : (0:ℝ) < r.den := by exact_mod_cast den_pos
  have a : 20 * (2^112 * (r.e:ℝ) - r.den * kept flags) ≤ 3 * (r.den:ℝ) * M := by
    exact_mod_cast test.1
  have b : 8 * (2^112 * (189*(r.p:ℝ)+12*r.t) - 189*r.den * kept weight) ≤
      189 * (r.den:ℝ) * (3*4^8) * M := by
    exact_mod_cast test.2
  have de : (M:ℝ) = massR := by norm_num [M,massR]
  have z : arg 5 = 4 := by norm_num [arg,LowVisits.size]
  obtain ⟨p,q,e⟩ := exact_row 5 45
  rw [z] at p q
  change (r.den:ℝ)*_ = r.e at e
  change (r.den:ℝ)*_ = r.p at p
  change (r.den:ℝ)*_ = r.t at q
  rw [de,←e] at a
  rw [de,←p,←q] at b
  rw [get t _ _ flags_correct,get t _ _ weight_correct,iter_add,iter_scale]
  constructor
  · apply le_of_mul_le_mul_left _ h
    linarith only [a]
  · apply le_of_mul_le_mul_left _ h
    linarith only [b]

open TermCheck.Payload (Slice Call Call.first baseData5)
open Guard.Letter Compressed

/-- Return a zero denominator if the stored price does not exist. -/
def stored (w : Word) : Slice :=
  ((baseData5.find? (fun e => e.word == w)).map Call.first).getD ⟨0,0⟩

abbrev cost := plainCost law63

theorem lookup (w : Word) (h : 0 < (stored w).den) :
    cost (letters w) = (stored w).real := by
  unfold stored at *
  cases e : baseData5.find? (fun c => c.word == w) with
  | none => simp [e] at h
  | some a =>
    have h' := List.find?_some e
    have he : a.word = w := beq_iff_eq.mp h'
    have p := endpoints.ordinary a (List.mem_of_find?_eq_some e)
    rw [he] at p
    exact p

def checkDiff (w v : Word) (b : ℤ) : Bool :=
  let s := stored w
  let t := stored v
  let c := 20 * (t.num*s.den - s.num*t.den)
  decide (0 < s.den ∧ 0 < t.den ∧ 120*(s.den:ℤ)*t.den ≤ c ∧ c ≤ b*s.den*t.den)

theorem diff_ok {w v : Word} {b : ℤ} (h : checkDiff w v b) :
    cost (letters v) - cost (letters w) ∈ Set.Icc 6 ((b:ℝ)/20) := by
  obtain ⟨h₁,h₂,a,c⟩ := of_decide_eq_true h
  rw [lookup w h₁,lookup v h₂,Slice.real,Slice.real]
  have lo : 120*((stored w).den:ℝ)*(stored v).den ≤
      20 * ((stored v).num*((stored w).den:ℝ) - (stored w).num*((stored v).den:ℝ)) := by
    exact_mod_cast a
  have hi : 20 * ((stored v).num*((stored w).den:ℝ) - (stored w).num*((stored v).den:ℝ)) ≤
      (b:ℝ)*(stored w).den*(stored v).den := by exact_mod_cast c
  have A : 0 < ((stored w).den:ℝ) := by exact_mod_cast h₁
  have B : 0 < ((stored v).den:ℝ) := by exact_mod_cast h₂
  constructor <;> field_simp <;> linarith only [lo,hi]

def ll (i : ℕ) : Word := List.replicate i false

theorem letters_ll (i : ℕ) : letters (ll i) = lows i := by
  simp [letters,lows,ll]

set_option maxHeartbeats 35000000 in
theorem small :
    (∀ i : Fin 8, checkDiff (ll i) (ll (i+1)) 121) ∧
    (∀ i : Fin 8, checkDiff (ll i) (ll i ++ [true]) 200) ∧
    (∀ i : Fin 7, checkDiff (ll i ++ [true]) (ll i ++ [true,true]) 121) := by
  decide +kernel

theorem last_cost (w : Guard.Word) (x : Guard.Letter) :
    cost (w++[x]) - cost w ∈ Set.Icc (0:ℝ) 11 := by
  have u : Bound run5 11 := cost5.machine _
  have h := Rise.integrate law63 (u.append w x)
  exact ⟨sub_nonneg.mpr h.1, sub_le_iff_le_add'.mpr h.2⟩

def Band (x n e r : ℝ) := x ∈ Set.Icc (6*n-6*r) (121/20*n + 4*e + 6*r)

theorem padded {x e : ℝ} (i k : ℕ) (he : 0 ≤ e)
    (all : x ∈ Set.Icc (0:ℝ) 11) (few : i < k → x ∈ Set.Icc 6 (121/20+4*e)) :
    Band x 1 e (4^i/4^k) := by
  by_cases h : i < k
  · have q := few h
    have p : 0 ≤ (4:ℝ)^i/4^k := by positivity
    constructor <;> linarith only [q.1,q.2,p]
  · have q : 1 ≤ (4:ℝ)^i/4^k := (one_le_div (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))
    constructor <;> linarith only [all.1,all.2,q,he]

theorem priceX (i : ℕ) : Band (X cost i) 1 0 (4^i/4^8) := by
  apply padded i 8 (by norm_num)
  · rw [X,lows_append]
    exact last_cost _ _
  intro h
  have v := diff_ok (small.1 ⟨i,h⟩)
  simp only [letters_ll] at v
  norm_num [X] at v ⊢
  exact v

theorem priceY (i : ℕ) : Band (Y cost i) 1 1 (4^i/4^7) := by
  apply padded i 7 (by norm_num) (last_cost _ _)
  intro h
  have z : i < 8 := by omega
  have v := diff_ok (small.2.1 ⟨i,z⟩)
  rw [show letters (ll i ++ [true]) = letters (ll i) ++ [H] by simp [letters],
      letters_ll] at v
  exact ⟨v.1,v.2.trans (by norm_num)⟩

theorem priceZ (i : ℕ) : Band (Z cost i) 1 0 (4^i/4^7) := by
  apply padded i 7 (by norm_num)
  · have h := last_cost (lows i ++ [H]) H
    rw [List.append_assoc] at h
    exact h
  intro h
  have v := diff_ok (small.2.2 ⟨i,h⟩)
  rw [show letters (ll i ++ [true,true]) = letters (ll i) ++ [H,H] by simp [letters],
    show letters (ll i ++ [true]) = letters (ll i) ++ [H] by simp [letters],letters_ll] at v
  exact ⟨v.1,v.2.trans (by norm_num)⟩

def excess (i : ℕ) (w : Word) :=
  4^i * (P 4 w - 1 + 12*T 4 w) / (3*4^8)

theorem excess_low (i : ℕ) (w : Word) :
    excess i (false :: w) = 4^i/4^8 + excess (i+1) w := by
  rw [excess,p_low,T,excess,pow_succ]
  ring

theorem excess_high (i : ℕ) (w : Word) :
    excess i (true :: w) = 4^i/4^7 + excess i w := by
  simp only [excess,P,T,List.count_cons_of_ne (by decide : true ≠ false)]
  ring

theorem Band.add {x y n m e f q r : ℝ} (a : Band x n e q) (b : Band y m f r) :
    Band (x+y) (n+m) (e+f) (q+r) :=
  ⟨by linarith only [a.1,b.1], by linarith only [a.2,b.2]⟩

theorem word_bound (i : ℕ) (w : Word) :
    Band (cost (lows i ++ letters w) - cost (lows i)) w.length (lastHigh w) (excess i w) := by
  induction w generalizing i with
  | nil => simp [Band,letters,excess,P,T,lastHigh]
  | cons x w ih =>
    cases x
    · rw [excess_low, show lastHigh (false :: w) = lastHigh w by cases w <;> simp [lastHigh],
        show lows i ++ letters (false :: w) = lows (i+1) ++ letters w by
          rw [lows_append,List.append_assoc]; rfl]
      have h := (priceX i).add (ih (i+1))
      rw [X,add_comm (1:ℝ),zero_add] at h
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      convert h using 1
      ring
    · rw [excess_high]
      cases w with
      | nil => simpa [letters,Y,excess,P,T,lastHigh] using priceY i
      | cons x w =>
        have er : Erases cost := Compressed.boundary law63
        rw [show lows i ++ letters (true::x::w) =
            lows i ++ H :: (if x then H else L) :: letters w by rfl,
          er,
          show (if x then H else L) :: letters w = letters (x::w) by rfl]
        have h := (priceZ i).add (ih i)
        rw [Z,add_comm (1:ℝ),zero_add] at h
        rw [List.length_cons,Nat.cast_add,Nat.cast_one,
          show lastHigh (true::x::w) = lastHigh (x::w) by simp [lastHigh]]
        convert h using 1
        ring

theorem envelope (w : Word) :
    Band (kernels.ordinary.total w - 6066896/3075975) (ShortGrid.len w)
      (lastHigh w) (excess 0 w) := by
  have b := word_bound 0 w
  simp only [lows,List.replicate_zero,List.nil_append,cost,Count.Closing.ordinary_empty] at b
  change Band ((Concrete.ordinary law63).total w - _) _ _ _
  unfold Concrete.ordinary
  rw [Machine.fromLaw_total]
  exact b

theorem aggregate (t : Grid5) :
    Band (loss t kernels.ordinary.total - 6066896/3075975 * (massR/2^112))
      (loss t ShortGrid.len) (loss t lastHigh) (loss t (excess 0)) := by
  let a := fun i => t.grid.full i - t.grid.kept i
  have sum : ∑ i, a i = massR/2^112 := by
    unfold a
    rw [sum_sub_distrib,t.grid.norm,t.grid.deficit]
  have h (i : Fin t.grid.size) := envelope (t.rows.get i).1
  have l := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i).1 (sub_nonneg.mpr (t.grid.lower i)))
  have u := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i).2 (sub_nonneg.mpr (t.grid.lower i)))
  simp only [mul_sub,mul_add,mul_left_comm (t.grid.full _ - t.grid.kept _) (6:ℝ),
    mul_left_comm (t.grid.full _ - t.grid.kept _) (121/20:ℝ),
    mul_left_comm (t.grid.full _ - t.grid.kept _) (4:ℝ),
    mul_comm (t.grid.full _ - t.grid.kept _) (6066896/3075975:ℝ),
    sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at l u
  unfold a at sum
  simp only [loss,Grid.loss,Tally.observed,←sum,sum_sub_distrib,mul_sub (6066896/3075975:ℝ)]
  exact ⟨l,u⟩

theorem excess_average (t : Grid5) :
    3*4^8 * loss t (excess 0) =
      loss t (fun w => P 4 w + 12*T 4 w) - massR/2^112 := by
  simp only [loss,Grid.loss,Tally.observed,excess,pow_zero,one_mul]
  rw [Finset.mul_sum]
  have m : ∑ i, (t.grid.full i - t.grid.kept i) = massR/2^112 := by
    rw [sum_sub_distrib,t.grid.norm,t.grid.deficit]
  rw [←m,←sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- Per unit of discarded mass the total ordinary price lies between
    25 and 28, including completion. -/
theorem saved (t : Grid5) :
    loss t kernels.ordinary.total ∈
      Set.Icc (25*massR/2^112) (28*massR/2^112) := by
  have h := aggregate t
  obtain ⟨e,w⟩ := lost t
  have q := excess_average t
  have r : loss t ShortGrid.len = 31047023905174529345603/2^112 := by
    simpa only [Nat.cast_ofNat,loss] using ShortGrid.lost_length t ShortGrid.loss5_14
  rw [r] at h
  unfold massR at *
  constructor <;> linarith only [h.1,h.2,e,w,q]

theorem base_saved (t : Grid5) :
    kernels.series.ordinary 50 - (baseData kernels.ordinary t).center ∈
      Set.Icc (25*massR/2^112/64) (28*massR/2^112/64) := by
  have h := saved t
  rw [loss,t.exact] at h
  change iter 5 kernels.ordinary.total (50-5) [] - t.grid.retain (t.observed kernels.ordinary.total)
    ∈ Set.Icc _ _ at h
  simp only [Kernels.series,baseSeq,baseData,RawBase.center]
  constructor <;> linarith only [h.1,h.2]

end
end HeapBounds.OmittedWords

#print axioms HeapBounds.OmittedWords.exact_row
#print axioms HeapBounds.OmittedWords.lost
#print axioms HeapBounds.OmittedWords.small
#print axioms HeapBounds.OmittedWords.word_bound
#print axioms HeapBounds.OmittedWords.saved

namespace HeapBounds.ShortGrid
open Filter Topology Truncation Concrete Concrete.Boundary Pricing Routing Routing.Sparse
open Finset Upper.Nav
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option Elab.async false

namespace PrefixCap
open TermCheck TermCheck.PrefixData Guard.Prefix
open scoped Classical

def Tight {u : ℝ} (o : Omitted u) : Prop := ∀ i, |o.delta i| ≤ 11

theorem row_ok (l : List Line) (r : Guard.Prefix.Row)
    (hr : r ∈ program (items l charges)) (w : Guard.Word) :
    |Guard.Prefix.delta r.pay w| ≤ 11 := by
  obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp ha
  cases t with
  | root => simp [Line.items] at ht
  | panel s b p =>
    simp only [Line.items,List.mem_singleton] at ht
    subst a
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact Amortized.increment (inputs s) w

theorem compiled {k s : ℕ} {p : Switch k s} {a u : ℝ}
    {grid : Fast.Tree} {rs : List ℝ} {l : List Line}
    (h : Expansion p a grid rs (items l charges))
    (g : (sparseRun k 13).Perm (Fast.report grid 13))
    (b : limit (items l charges) ≤ u / 10^28) :
    Tight (compile h g b).omission := by
  intro i
  let t := program (items l charges)
  let j := (Fintype.equivFin (Slot t.get)).symm i
  exact row_ok l _ (List.get_mem t j.1) j.2

theorem nothing : Tight noOmission := by
  intro i
  exact Fin.elim0 i

theorem tight_loss {u : ℝ} {o : Omitted u} (h : Tight o) :
    |o.value| ≤ u / 10^28 * 11 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right o.variation (by norm_num : (0:ℝ) ≤ 11)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

structure Checked (b : Tables) : Prop where
  g6 : Tight b.guard6
  g7 : Tight b.guard7
  g8 : Tight b.guard8
  j6 : Tight b.first6
  j7 : Tight b.first7
  j8 : Tight b.first8

theorem checked (t : Tallies) : Checked (verified.tables t) := by
  let e := concrete_expansions Stake.classes
  exact ⟨compiled e.g6 (Fast.table6 13) (g6_budget charges),
    compiled e.g7 (Fast.table7 13) (g7_budget charges),
    compiled e.g8 (Fast.table8 13) (g8_budget charges),
    compiled e.j6 (Fast.table6 13) (j6_budget charges),
    compiled e.j7 (Fast.table7 13) (j7_budget charges),
    compiled e.j8 (Fast.table8 13) (j8_budget charges)⟩

end PrefixCap

def costGap {k s : ℕ} {m u : ℝ} (p : Switch k s) (scale : ℝ) (t : Tally k 13 m)
    (o : Omitted u) := changeSeq p scale 50 - retained p scale t o

theorem switch_error {k s n : ℕ} {m u r c v : ℝ} (p : Switch k s) (t : Tally k 13 m)
    (o : Omitted u) (ho : PrefixCap.Tight o) (hn : lengthLoss k 13 n) (hr : 0 ≤ r)
    (h : ∀ w, |p.diff w| ≤ c + len w * v) :
    |costGap p r t o| ≤ r*((m*c+n*v)/2^112) + u/10^28*11 := by
  unfold costGap changeSeq retained
  rw [← sub_add, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ (PrefixCap.tight_loss ho))
  rw [abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (affine_loss t hn _ h) hr

/-- Same four centers, new error allowances at height 50 only. -/
theorem interval50 (p : Populations) (hp : p.base = law63) (b : Tables) (hc : Centers p.kernels b)
    (hb : PrefixCap.Checked b) :
    15189763059147472341 ≤ 10^19 * p.kernels.series.sum 50 ∧
    10^19 * p.kernels.series.sum 50 ≤ 15189763059149601553 := by
  have rb : p.kernels.series.ordinary 50 - (baseData p.kernels.ordinary b.base).center ∈
      Set.Icc (25*massR/2^112/64) (28*massR/2^112/64) := by
    change baseSeq (ordinary p.base) 50 - (baseData (ordinary p.base) b.base).center ∈ _
    rw [hp]
    exact OmittedWords.base_saved _
  have u₅ : Amortized.Bound run5 11 := Amortized.cost5.machine _
  have u₆ : Amortized.Bound run6 13 := Amortized.cost6.machine _
  have u₇ : Amortized.Bound run7 15 := Amortized.cost7.machine _
  have u₈ : Amortized.Bound run8 17 := Amortized.cost8.machine _
  have hy := supply.1
  have hv := supply.2.2.1
  have h7 := supply.2.2.2.1
  have h8 := supply.2.2.2.2.1
  have hw : 0 < w6 := by unfold w6; positivity
  have hw' : 0 < w7 := by unfold w7; positivity
  have h6 : 0 < accept6 := by rw [accept6_exact]; positivity
  have af := switch_error (r := scale5) p.kernels.firstFive b.at5 noOmission PrefixCap.nothing loss5_13
    (by unfold scale5; positivity)
    (u₅.first (k := 5) (by decide) (by norm_num [finishBound])
      (thirtyOne.initial p.first5) (thirtyOne.same_finish p.first5))
  have g := add_three
    (switch_error (r := y/128) p.kernels.g6 b.at6 b.guard6 hb.g6 loss6_13 (by positivity)
      (Amortized.merge (a := layer5) (k := 6) ⟨fun x => Empty.elim x⟩ (by decide)
        u₆ (by decide) (by norm_num [finishBound]) p.guard6))
    (switch_error (r := q7/256) p.kernels.g7 b.at7 b.guard7 hb.g7 loss7_13 (by positivity)
      (Amortized.merge (a := layer6) (k := 7) ⟨fun x => Empty.elim x⟩ (by decide)
        u₇ (by decide) (by norm_num [finishBound]) p.guard7))
    (switch_error (r := q8/512) p.kernels.g8 b.at8 b.guard8 hb.g8 loss8_13 (by positivity)
      (Amortized.merge (a := layer7) (k := 8) ⟨fun x => Empty.elim x⟩ (by decide)
        u₈ (by decide) (by norm_num [finishBound]) p.guard8))
  have j := add_three
    (switch_error (r := scale6*accept6) p.kernels.j6 b.at6 b.first6 hb.j6 loss6_13
      (by unfold scale6; positivity)
      (u₆.first (k := 6) (by decide) (by norm_num [finishBound])
        (layer5.initial p.first6) (layer5.same_finish p.first6)))
    (switch_error (r := scale7) p.kernels.j7 b.at7 b.first7 hb.j7 loss7_13
      (by unfold scale7; positivity)
      (u₇.first (k := 7) (by decide) (by norm_num [finishBound])
        (layer6.initial p.first7) (layer6.same_finish p.first7)))
    (switch_error (r := scale8) p.kernels.j8 b.at8 b.first8 hb.j8 loss8_13
      (by unfold scale8; positivity)
      (u₈.first (k := 8) (by decide) (by norm_num [finishBound])
        (layer7.initial p.first8) (layer7.same_finish p.first8)))
  obtain ⟨f0,f5,fg,fj⟩ := hc
  rw [Sequences.sum]
  simp only [Kernels.series] at rb ⊢
  unfold costGap at af
  norm_num [abs_le,CenterCheck,scale5,scale6,scale7,scale8,massR,mass5,mass6,mass7,mass8,
    accept6_exact,q7,q8,w7,w6,v,t,x,y,z] at rb af g j f0 f5 fg fj ⊢
  constructor <;> linarith only [rb.1,rb.2,af.1,af.2,g.1,g.2,j.1,j.2,
    f0.1,f0.2,f5.1,f5.2,fg.1,fg.2,fj.1,fj.2]

/-- A narrower enclosure for the very same coefficient. The two outward
    roundings concern the height-50 sum and the tail, in units of 10^(-19). -/
theorem enclosure :
    15189763059147676622 ≤ 10^19 * coefficient ∧
    10^19 * coefficient ≤ 15189763059149868007 := by
  have s := interval50 populations rfl _ (verified.source (fromTests Fast.tested)).centers
    (PrefixCap.checked _)
  have t := signed_tail 50 (by decide)
  change _ ≤ 10^19 * kernels.series.sum 50 ∧ 10^19 * kernels.series.sum 50 ≤ _ at s
  norm_num at t
  constructor <;> linarith only [s.1,s.2,t.1,t.2]

open Inventory Inventory.Lower.Sorting Inventory.Pairing ConcreteRun

/-- Reuse the given witness, keeping k in the additive constant. -/
theorem reuse {s : Tree} {p : Prog} {k : ℕ} {c : ℝ}
    (hs : Perfect k s) (fs : Fits s.keys.length s) (g : Good s.keys.length s p)
    (hm : mean s.keys.length p + 2*((k:ℝ)+1) < c * (2:ℝ)^k) :
    ∀ n : ℕ, ∃ (h : ℕ) (t : Tree) (q : Prog), Complete h t ∧ Fits n t ∧
      t.keys.length = n ∧ Good n t q ∧ mean n q ≤ c*n + 2*((k:ℝ)+1)*2^(k+1) := by
  have packet : Packet k c := by
    intro n t ht ft
    obtain ⟨q,gq,eq⟩ := embed_perfect_eq hs ht fs ft g
    have count : (t.keys.length:ℝ) + 1 = (2:ℝ)^k := by exact_mod_cast ht.count
    refine ⟨q,gq,?_⟩
    rw [eq,count]
    linarith only [hm]
  have nonneg := (show PerfectRate c from ⟨k,s,p,hs,fs,g,by linarith only [hm]⟩).nonneg
  intro n
  obtain ⟨h,t,ht,ft,len⟩ := complete_exists n
  obtain ⟨q,gq,cost⟩ := lift_all packet nonneg n ht ft
  rw [len] at cost
  exact ⟨h,t,q,ht,ft,len,gq,cost⟩

set_option linter.concreteInstances false in
/-- Every sufficiently large level count works for the actual quota
    programs, with any fixed orders on the four finite alphabets.
    The only asymptotic input on the inventories is exact_limit. -/
theorem blocks [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S] {c : ℝ} (hc : coefficient < c) :
    ∀ᶠ k in atTop, ∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧ mean s.keys.length p = (book k).f8 * (2:ℝ)^k ∧
      mean s.keys.length p + 2*((k:ℝ)+1) < c * (2:ℝ)^k := by
  -- Twice ordinaryTail k bounds the normalized join allowance and tends to zero.
  have lim := exact_limit.add (ordinary_tail_zero.const_mul 2)
  rw [mul_zero,add_zero] at lim
  filter_upwards [valid,lim.eventually_lt_const hc] with k hk bound
  obtain ⟨s,p,hs,fs,g,e⟩ := hk.2.2.2.2
  refine ⟨s,p,hs,fs,g,e,?_⟩
  rw [e]
  change (book k).f8 + 2 * ordinaryTail k < c at bound
  rw [ordinaryTail,pow_succ] at bound
  field_simp at bound
  linarith only [bound]

@[instance_reducible] private def indexOrder (α : Type) [Fintype α] : LinearOrder α :=
  LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective

/-- Use one of those very programs, with the orders of adaptive_coefficient. -/
theorem improved : Achievable 1.518976305915 := by
  have e : coefficient < 1.518976305915 := by linarith only [enclosure.2]
  obtain ⟨k,s,p,hs,fs,g,_,h⟩ :=
    (@blocks (@indexOrder Lower.Sorting.State alphabet) (@indexOrder layer5.S Routed.states)
      (@indexOrder layer6.S s6) (@indexOrder layer7.S s7) _ e).exists
  exact ⟨2*((k:ℝ)+1)*2^(k+1),reuse hs fs g h⟩

end
end HeapBounds.ShortGrid

#print axioms HeapBounds.ShortGrid.affine_loss
#print axioms HeapBounds.ShortGrid.PrefixCap.checked
#print axioms HeapBounds.ShortGrid.interval50
#print axioms HeapBounds.ShortGrid.enclosure
#print axioms HeapBounds.ShortGrid.reuse
#print axioms HeapBounds.ShortGrid.blocks
#print axioms HeapBounds.ShortGrid.improved

#print axioms HeapBounds.ShortGrid.unrounded
#print axioms HeapBounds.ShortGrid.exact_length
#print axioms HeapBounds.ShortGrid.lost_length
#print axioms HeapBounds.ShortGrid.loss5_14
#print axioms HeapBounds.ShortGrid.loss5_13
#print axioms HeapBounds.ShortGrid.loss6_13
#print axioms HeapBounds.ShortGrid.loss7_13
#print axioms HeapBounds.ShortGrid.loss8_13

#print axioms HeapBounds.ShortGrid.total_step
#print axioms HeapBounds.ShortGrid.signed_tail
