import HeapBounds.VisitSystem
import HeapBounds.Guard

/-! Relate the positive transitions on concrete states to the signed
word recursion. Step.price includes both the immediate charge and
any future price on the full output state. -/
namespace HeapBounds.Truncation.Concrete
open HeapBounds.Guard.Mark HeapBounds.Guard.Letter HeapBounds.Guard.Law
noncomputable section

def letter : Guard.Letter → Bool
  | L => false
  | H => true

def letters : Routing.Word → Guard.Word := List.map (fun x => if x then H else L)

theorem letter_round (w : Routing.Word) : (letters w).map letter = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [letters,letter] at ih ⊢ <;> exact ih

def Machine.quote {S : Type} {v c : ℕ} (M : Machine S v c) (x : S)
    (w : Guard.Word) : ℝ := M.charge (w.map letter) x + M.close (w.map letter) x

theorem Machine.price {S : Type} {v c : ℕ} (M : Machine S v c) (x : S)
    (a : Guard.Letter) (w : Guard.Word) : M.quote x (a::w) =
    (M.run (letter a) x).price (fun y => M.quote y w) := by
  simp only [quote,List.map_cons,charge,close,Step.price,Dist.add,add_assoc]

theorem Dist.exchange {S T : Type} (p : Dist S) (d : Guard.Law T)
    (f : S → T → ℝ) :
    p.eval (fun x => Guard.Law.eval d (f x)) = Guard.Law.eval d (fun w => p.eval (fun x => f x w)) := by
  induction d with
  | nil => simp [Dist.const]
  | cons e d ih =>
    obtain ⟨a,w⟩ := e
    simp only [eval_cons,Dist.add,Dist.mul,ih]

/-- The incoming state can be random and have a nonzero charge.
Mass one is needed to place this charge on a single child. -/
theorem Step.left {S : Type} {v n : ℕ} (p : Step S v) (hn : 1 < n)
    (w : Guard.Word) (t : Guard.Mark) (f : S → Guard.Price) (g : Guard.Price) :
    p.price (fun x => Guard.cost n w t (f x) g) =
      Guard.cost n w t (fun z => p.price (fun x => f x z)) g := by
  simp only [Step.price,Guard.separate,Dist.add,Dist.const,Dist.exchange,eval_add,
    eval_const,Guard.marginal_mass hn]
  ring

theorem Step.right {S : Type} {v n : ℕ} (p : Step S v) (hn : 1 < n)
    (w : Guard.Word) (t : Guard.Mark) (f : Guard.Price) (g : S → Guard.Price) :
    p.price (fun x => Guard.cost n w t f (g x)) =
      Guard.cost n w t f (fun z => p.price (fun x => g x z)) := by
  simp only [Step.price,Guard.separate,Dist.add,Dist.const,Dist.exchange,eval_add,
    eval_const,Guard.marginal_mass hn]
  ring

theorem symmetric (n : ℕ) (w : Guard.Word) (f g : Guard.Price) :
    Guard.cost n w U f g = Guard.cost n w U g f ∧
    Guard.cost n w (D true) f g = Guard.cost n w (D false) g f := by
  induction w generalizing f g with
  | nil => simp [Guard.cost,add_comm]
  | cons a w ih =>
    have hu := (ih (fun v => f (L::v)) g).1
    have hw := (ih f (fun v => g (L::v))).1
    have hd := (ih f (fun v => g (H::v))).2
    have hb := (ih g (fun v => f (H::v))).2
    simp only [Guard.cost,Guard.transitions,eval_append,eval_scale,Guard.ordinary,eval_cons,
      eval_nil,Guard.Step.emit,ite_true,Bool.false_eq_true,ite_false,
      show (true = false) = False by decide]
    rw [hu,hw,hd,hb]
    constructor <;> ring

/-- Price when a fixed physical side carries the chosen child. -/
def side (i : Bool) (n : ℕ) (w : Guard.Word) (t : Guard.Mark) (f g : Guard.Price) : ℝ :=
  if i then Guard.cost n w t g f else Guard.cost n w t f g

def prefixPrice : Guard.Letter → Guard.Price → Guard.Price := fun a f w => f (a::w)

theorem ordinaryH (n : ℕ) (w : Guard.Word) (f g : Guard.Price) :
    Guard.cost n (H::w) (D false) f g =
      1 + Guard.cost n w (D false) (prefixPrice H f) g := by
  unfold prefixPrice
  simp [Guard.cost,Guard.transitions,Guard.ordinary,Guard.highProb,Guard.Step.emit]

theorem ordinaryL (n : ℕ) (w : Guard.Word) (f g : Guard.Price) :
    Guard.cost n (L::w) (D false) f g =
      (Prob.reciprocal (2*n+1)).combine
        (1 + Guard.cost n w (D false) (prefixPrice H f) g) (Guard.cost n w U (prefixPrice L f) g) := by
  unfold prefixPrice
  simp [Guard.cost,Guard.transitions,Guard.ordinary,Guard.highProb,Guard.Step.emit,
    Prob.reciprocal,Prob.combine]
  ring

theorem unknownCost (n : ℕ) (w : Guard.Word) (a : Guard.Letter) (f g : Guard.Price) :
    Guard.cost n (a::w) U f g = 1 + Prob.half.combine
      (Guard.cost n (a::w) (D false) f g) (Guard.cost n (a::w) (D false) g f) := by
  rw [← (symmetric n (a::w) f g).2]
  simp only [Guard.cost,Guard.transitions,eval_append,eval_scale,Guard.ordinary,eval_cons,eval_nil,
    Prob.half,Prob.reciprocal,Prob.combine,Nat.cast_ofNat,Guard.Step.emit]
  ring

theorem guardH (n : ℕ) (i : Bool) (w : Guard.Word) (f g : Guard.Price) :
    side i n (H::w) (E i) f g =
      1 + Guard.bit i + side i n w (E i) (prefixPrice H f) g := by
  unfold prefixPrice
  cases i <;> simp [side,Guard.cost,Guard.transitions,Guard.Step.emit]

/-- Within the two highest slots of the guarded child one root test
is needed only for the highest slot. This scalar identity expresses
the signed open expansion as a convex mixture. -/
theorem guard_slots {n : ℕ} (hn : 1 < n) (i : Bool) (lo hi keep : ℝ) :
    (Prob.reciprocal (2*n+1)).combine (keep + 1)
      ((Prob.reciprocal (2*n)).combine keep
        (if i then (Prob.reciprocal n).combine hi lo else lo)) =
    Guard.lower n i * lo + (Guard.q n - Guard.lower n i) * hi +
      (1-Guard.q n) * (keep + 1/2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  cases i <;> simp [Guard.lower,Guard.bit,Guard.q,Prob.combine,Prob.reciprocal] <;>
    field_simp <;> ring

theorem guardL {n : ℕ} (hn : 1 < n) (i : Bool) (w : Guard.Word) (f g : Guard.Price) :
    let hi := side i n w (D false) (prefixPrice H f) g
    let lo := ((n:ℝ)*side i n w (D false) (prefixPrice L f) g-hi) / ((n:ℝ)-1)
    let keep := side i n w (E i) (prefixPrice H f) g + Guard.bit i
    side i n (L::w) (E i) f g =
      (Prob.reciprocal (2*n+1)).combine (keep + 1)
        ((Prob.reciprocal (2*n)).combine keep
          (if i then (Prob.reciprocal n).combine hi lo else lo)) := by
  dsimp only
  rw [guard_slots hn]
  unfold prefixPrice
  cases i <;> simp only [side,ite_true,Bool.false_eq_true,ite_false,
    Guard.cost,Guard.open_expansion,Guard.Step.emit,show (true = false) = False by decide] <;> ring

theorem Step.either {S : Type} {v n : ℕ} (p : Step S v) (hn : 1 < n)
    (i : Bool) (w : Guard.Word) (t : Guard.Mark) (f : S → Guard.Price) (g : Guard.Price) :
    p.price (fun x => side i n w t (f x) g) =
      side i n w t (fun z => p.price (fun x => f x z)) g := by
  cases i
  · exact p.left hn w t f g
  · exact p.right hn w t g f

theorem Step.map_price {S T : Type} {v : ℕ} (x : Step S v) (g : S → T) (f : T → ℝ) :
    (x.map g).price f = x.price (fun z => f (g z)) := rfl

theorem Step.tests_price {S : Type} {v : ℕ} (x : Step S v) (m : ℕ) (f : S → ℝ) :
    (x.tests m).price f = x.price f + m := by
  simp only [Step.tests,Step.pay,Step.price]
  ring

theorem Step.lift_price {S : Type} {v u : ℕ} (x : Step S v) (h : v ≤ u) (f : S → ℝ) :
    (x.lift h).price f = x.price f := rfl

namespace Level
variable {n v c p : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending) (hn : 1 < n)

abbrev pay := (a.machine ne).quote

def residual (w : Guard.Word) (i : Bool) (t : Guard.Mark) (y : a.S) (x : a.S) :=
  side i n w t (a.pay ne x) (a.pay ne y)

def predict (w : Guard.Word) : a.Next → ℝ
  | .inl (.d x y) => Guard.cost n w (D false) (a.pay ne x) (a.pay ne y)
  | .inl (.e i x y) => a.residual ne w i (E i) y (.inl x)
  | .inr (.u x y) => Guard.cost n w U (a.pay ne x) (a.pay ne y)
  | .inr (.q x _) => (ne.false x).elim

include hn in
theorem visit_side (w : Guard.Word) (i : Bool) (t : Guard.Mark) (y x : a.S)
    (b : Guard.Letter) :
    ((a.machine ne).run (letter b) x).price (a.residual ne w i t y) =
      side i n w t (prefixPrice b (a.pay ne x)) (a.pay ne y) := by
  rw [show a.residual ne w i t y =
    (fun z => side i n w t (a.pay ne z) (a.pay ne y)) from rfl,Step.either _ hn]
  unfold prefixPrice
  simp only [pay,Machine.price]

include hn in
theorem open_j (w : Guard.Word) (i : Bool) (t : Guard.Mark) (y : a.S) (x : a.Known) :
    (a.J true x).price (fun z => a.residual ne w i t y (.inl z)) =
      side i n w t (prefixPrice .H (a.pay ne (.inl x))) (a.pay ne y) - 1 := by
  rw [← a.visit_side ne hn]
  change _ = (a.knownH true x).price _ - 1
  simp only [knownH,Step.price,Step.tests,Step.pay,Nat.cast_one,Step.map,Dist.map]
  ring

include hn in
theorem open_k (w : Guard.Word) (i : Bool) (t : Guard.Mark) (y : a.S) (x : a.Known) :
    (a.K true x).price (a.residual ne w i t y) =
      ((n:ℝ)*side i n w t (prefixPrice .L (a.pay ne (.inl x))) (a.pay ne y) -
        side i n w t (prefixPrice .H (a.pay ne (.inl x))) (a.pay ne y)) / ((n:ℝ)-1) := by
  rw [a.open_kernel hn,← a.visit_side ne hn,← a.visit_side ne hn]
  rfl

include hn in
theorem j_price (w : Guard.Word) (x : a.Directed) :
    ((a.j true x).map Sum.inl).price (a.predict ne w) + 1 =
      a.predict ne (.H::w) (.inl x) := by
  cases x with
  | d x y =>
    rw [Step.map_price,j,Step.lift_price,Step.map_price,predict,ordinaryH]
    rw [add_comm]
    exact congrArg (1 + ·) (a.visit_side ne hn w false (D false) y x .H)
  | e i x y =>
    rw [Step.map_price,j,Step.lift_price,Step.tests_price,Step.map_price]
    change (a.J true x).price (fun z => a.residual ne w i (E i) y (.inl z)) + _ + 1 =
      side i n (.H::w) (E i) (a.pay ne (.inl x)) (a.pay ne y)
    rw [a.open_j ne hn,guardH]
    have he : (bit i : ℝ) = Guard.bit i := by cases i <;> simp [bit,Guard.bit]
    rw [Nat.cast_add,Nat.cast_one,he]
    ring

include hn in
theorem k_directed (w : Guard.Word) (x y : a.S) :
    (a.k true (.d x y)).price (a.predict ne w) =
      Guard.cost n w U (prefixPrice .L (a.pay ne x)) (a.pay ne y) := by
  rw [k,Step.lift_price,Step.map_price]
  have e : (fun z => a.predict ne w (a.returned y z)) =
      (fun z => a.residual ne w false U y (Sum.elim id (fun r => (ne.false r).elim) z)) := by
    funext z
    cases z with
    | inl r => rfl
    | inr r => exact (ne.false r).elim
  rw [e]
  exact a.visit_side ne hn w false U y x .L

include hn in
theorem k_guard (w : Guard.Word) (i : Bool) (x : a.Known) (y : a.S) :
    let f := a.pay ne (.inl x)
    let g := a.pay ne y
    let hi := side i n w (D false) (prefixPrice .H f) g
    let lo := ((n:ℝ)*side i n w (D false) (prefixPrice .L f) g-hi) / ((n:ℝ)-1)
    let keep := side i n w (E i) (prefixPrice .H f) g + Guard.bit i
    (a.k true (.e i x y)).price (a.predict ne w) =
      (Prob.reciprocal (2*n)).combine keep
          (if i then (Prob.reciprocal n).combine hi lo else lo) := by
  dsimp only
  rw [k,Step.mix_price]
  congr 1
  · have e := a.j_price ne hn w (.e i x y)
    simp only [predict,residual,guardH] at e
    linarith
  · have he : (fun z => a.predict ne w (a.guardOut i y z)) = a.residual ne w i (D false) y := by
      cases i <;> rfl
    cases i
    · simp only [Bool.false_eq_true,ite_false,Step.lift_price,Step.map_price]
      rw [show (fun z => a.predict ne w (a.guardOut false y z)) =
          a.residual ne w false (D false) y from he,a.open_k ne hn]
    · simp only [ite_true,Step.mix_price,Step.lift_price,Step.tests_price,
        Step.map_price,Nat.cast_one]
      rw [show (fun z => a.predict ne w (a.guardOut true y z)) =
          a.residual ne w true (D false) y from he,a.open_k ne hn]
      congr 1
      change (a.J true x).price (fun z => a.residual ne w true (D false) y (.inl z)) + 1 = _
      rw [a.open_j ne hn,sub_add_cancel]

include hn in
theorem known_price (w : Guard.Word) (x : a.Directed) (b : Guard.Letter) :
    (((a.upper ne).machine ⟨fun r => Empty.elim r⟩).run (letter b) (.inl x)).price
        (a.predict ne w) = a.predict ne (b::w) (.inl x) := by
  cases b with
  | H =>
    change (((a.j true x).map (fun z => (Sum.inl z : a.Next))).tests 1).price (a.predict ne w) = _
    rw [Step.tests_price,Nat.cast_one,a.j_price ne hn]
  | L =>
    change ((a.upper ne).knownL true x).price (a.predict ne w) = _
    erw [knownL,Step.mix_price,Step.lift_price]
    change (Prob.reciprocal (2*n+1)).combine
        ((((a.j true x).map Sum.inl).tests 1).price (a.predict ne w))
        ((a.k true x).price (a.predict ne w)) = _
    rw [Step.tests_price,Nat.cast_one,a.j_price ne hn]
    cases x with
    | d x y =>
      rw [a.k_directed ne hn,predict,predict,ordinaryL,ordinaryH]
    | e i x y =>
      rw [a.k_guard ne hn,predict,predict,residual,residual,guardH,guardL hn]
      congr 1
      ring

include hn in
theorem plain_price (w : Guard.Word) (x y : a.S) (b : Guard.Letter) :
    (((a.upper ne).machine ⟨fun r => Empty.elim r⟩).run (letter b) (a.unknown x y)).price
        (a.predict ne w) = a.predict ne (b::w) (a.unknown x y) := by
  have h (r s : a.S) := a.known_price ne hn w (.d r s) b
  unfold unknown
  rw [predict,unknownCost]
  change _ = 1 + Prob.half.combine (a.predict ne (b::w) (.inl (.d x y)))
      (a.predict ne (b::w) (.inl (.d y x)))
  rw [← h,← h]
  cases b with
  | L =>
    change ((Step.mix Prob.half (a.orderedL true x y) (a.orderedL true y x)).tests 1).price
      (a.predict ne w) = 1 + Prob.half.combine ((a.orderedL true x y).price (a.predict ne w))
        ((a.orderedL true y x).price (a.predict ne w))
    rw [Step.tests_price,Step.mix_price,Nat.cast_one,add_comm]
  | H =>
    let calls (r s : a.S) := (a.high true r).map (fun z => a.dir z s)
    change (Step.mix Prob.half ((calls x y).tests 2) ((calls y x).tests 2)).price
      (a.predict ne w) = 1 + Prob.half.combine (((calls x y).tests 1).price (a.predict ne w))
        (((calls y x).tests 1).price (a.predict ne w))
    rw [Step.mix_price]
    simp only [Step.tests_price,Prob.combine,Nat.cast_ofNat,Nat.cast_one]
    ring

include hn in
theorem projection (w : Guard.Word) (z : a.Next) :
    ((a.upper ne).machine ⟨fun r => Empty.elim r⟩).quote z w = a.predict ne w z := by
  induction w generalizing z with
  | nil =>
    rcases z with (⟨x,y⟩ | ⟨i,x,y⟩) | (⟨x,y⟩ | ⟨x,y⟩)
    · simp [predict,Guard.cost,pay,Machine.quote,Machine.charge,Machine.close,machine,upper,finishNext]
    · cases i <;> simp [predict,residual,side,Guard.cost,pay,Machine.quote,Machine.charge,
        Machine.close,machine,upper,finishNext,add_comm]
    · simp [predict,Guard.cost,pay,Machine.quote,Machine.charge,Machine.close,machine,upper,finishNext]
    · exact (ne.false x).elim
  | cons b w ih =>
    erw [Machine.price]
    have eq := funext ih
    refine Eq.trans (congrArg (fun f : a.Next → ℝ =>
      (((a.upper ne).machine ⟨fun r => Empty.elim r⟩).run (letter b) z).price f) eq) ?_
    rcases z with z | (⟨x,y⟩ | ⟨x,y⟩)
    · exact a.known_price ne hn w z b
    · exact a.plain_price ne hn w x y b
    · exact (ne.false x).elim

end Level

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.guardL
#print axioms HeapBounds.Truncation.Concrete.Level.projection
