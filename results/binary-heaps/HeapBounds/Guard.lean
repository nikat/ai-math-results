import HeapBounds.Regroup

/-!
# Signed marginal child prices for the guarded comparison

A finite signed law is a list of weighted atoms. Repeated words remain
separate in this representation. The proofs do not assume independence
of the child words. The routing probabilities are the inputs of this
calculation, including the signed expansion for a vacant open group.
-/

namespace HeapBounds.Guard
noncomputable section

abbrev Law (α : Type) := List (ℝ × α)

namespace Law

variable {α β : Type}

def eval (d : Law α) (f : α → ℝ) : ℝ :=
  (d.map (fun e => e.1 * f e.2)).sum

def mass (d : Law α) := eval d (fun _ => 1)

def scale (r : ℝ) (d : Law α) : Law α :=
  d.map (fun e => (r * e.1, e.2))

def push (d : Law α) (g : α → β) : Law β :=
  d.map (fun e => (e.1, g e.2))

def mix (d : Law α) (g : α → Law β) : Law β :=
  d.flatMap (fun e => scale e.1 (g e.2))

@[simp] theorem eval_nil (f : α → ℝ) : eval [] f = 0 := by
  simp [eval]

@[simp] theorem eval_cons (r : ℝ) (a : α) (d : Law α) (f : α → ℝ) :
    eval ((r,a)::d) f = r * f a + eval d f := by
  simp [eval]

theorem eval_append (a b : Law α) (f : α → ℝ) :
    eval (a ++ b) f = eval a f + eval b f := by
  simp [eval]

theorem eval_scale (r : ℝ) (d : Law α) (f : α → ℝ) :
    eval (scale r d) f = r * eval d f := by
  induction d with
  | nil => simp [scale]
  | cons e d ih =>
    rcases e with ⟨s,x⟩
    rw [show scale r ((s,x)::d) = (r*s,x)::scale r d from rfl,eval_cons,ih,eval_cons]
    ring

theorem eval_push (d : Law α) (g : α → β) (f : β → ℝ) :
    eval (push d g) f = eval d (fun a => f (g a)) := by
  simp [eval, push, Function.comp_def]

theorem eval_mix (d : Law α) (g : α → Law β) (f : β → ℝ) :
    eval (mix d g) f = eval d (fun a => eval (g a) f) := by
  induction d with
  | nil => simp [mix]
  | cons e d ih =>
    rcases e with ⟨s,x⟩
    rw [show mix ((s,x)::d) g = scale s (g x) ++ mix d g from rfl,
      eval_append,eval_scale,ih,eval_cons]

theorem eval_add (d : Law α) (f g : α → ℝ) :
    eval d (fun a => f a + g a) = eval d f + eval d g := by
  induction d with
  | nil => simp
  | cons e d ih =>
    rcases e with ⟨s,x⟩
    rw [eval_cons,eval_cons,eval_cons,ih]
    ring

theorem eval_const (d : Law α) (c : ℝ) :
    eval d (fun _ => c) = mass d * c := by
  unfold mass
  induction d with
  | nil => simp
  | cons e d ih =>
    rcases e with ⟨s,x⟩
    rw [eval_cons,eval_cons,ih]
    ring

theorem mass_push (d : Law α) (g : α → β) : mass (push d g) = mass d :=
  eval_push d g (fun _ => 1)

theorem mass_mix (d : Law α) (g : α → Law β) :
    mass (mix d g) = eval d (fun a => mass (g a)) :=
  eval_mix d g (fun _ => 1)

end Law

open Law

inductive Letter | L | H
inductive Mark | U | D (winner : Bool) | E (openSide : Bool)
abbrev Word := List Letter
abbrev Price := Word → ℝ

open Mark Letter

/-- Left is false, right is true. -/
structure Step where
  next : Mark
  side : Bool
  letter : Letter
  charge : ℝ

def Step.emit (s : Step) (side : Bool) (w : Word) : Word :=
  if s.side = side then s.letter :: w else w

def bit (i : Bool) : ℝ := if i then 1 else 0

def ordinary (i : Bool) (high expose : ℝ) : Law Step :=
  [(1-high, ⟨U,i,L,expose⟩), (high, ⟨D i,i,H,1+expose⟩)]

def highProb (m : ℕ) : Letter → ℝ
  | L => 1 / (2*(m:ℝ)+1)
  | H => 1

/-- m keys per child, 2m+1 at the parent. -/
def q (m : ℕ) : ℝ := (2*(m:ℝ)+1-2)/(2*(m:ℝ)+1)
def lower (m : ℕ) (i : Bool) := q m * (1-bit i/(m:ℝ))

/-- In the two low outputs of a guard, the left child wins, regardless
of the side just visited. -/
def transitions (m : ℕ) : Mark → Letter → Law Step
  | U, a => scale (1/2) (ordinary false (highProb m a) 1) ++
            scale (1/2) (ordinary true (highProb m a) 1)
  | D i, a => ordinary i (highProb m a) 0
  | E i, H => [(1, ⟨E i,i,H,1+bit i⟩)]
  | E i, L =>
    let s := lower m i
    [(s*(m:ℝ)/((m:ℝ)-1), ⟨D false,i,L,0⟩),
     (-s/((m:ℝ)-1), ⟨D false,i,H,0⟩),
     (q m-s, ⟨D false,i,H,0⟩),
     (1-q m, ⟨E i,i,H,1/2+bit i⟩)]

/-- The first two signed terms implement (m L - H)/(m - 1) even when
the payoff includes an arbitrary continuation after the open fill. -/
theorem open_expansion (m : ℕ) (i : Bool) (f : Step → ℝ) :
    eval (transitions m (E i) L) f =
      lower m i * (((m:ℝ) * f ⟨D false,i,L,0⟩ - f ⟨D false,i,H,0⟩) / ((m:ℝ)-1)) +
      (q m - lower m i) * f ⟨D false,i,H,0⟩ +
      (1-q m) * f ⟨E i,i,H,1/2+bit i⟩ := by
  simp only [transitions,eval_cons,eval_nil]
  ring

theorem transition_mass {m : ℕ} (hm : 1 < m) (t : Mark) (a : Letter) :
    mass (transitions m t a) = 1 := by
  unfold mass
  cases t with
  | U => simp only [transitions,eval_append,eval_scale,ordinary,eval_cons,eval_nil]; ring
  | D i => simp only [transitions,ordinary,eval_cons,eval_nil]; ring
  | E i =>
    cases a with
    | H => simp [transitions]
    | L =>
      rw [open_expansion]
      have pos : 1 < (m:ℝ) := by exact_mod_cast hm
      have nz := sub_ne_zero.mpr (ne_of_gt pos)
      rw [mul_one,div_self nz]
      ring

/-- Direct price recursion. The charge carried to the two children is
evaluated on the complete pair of emitted words. Empty words include
the two completion costs. -/
def cost (m : ℕ) : Word → Mark → Price → Price → ℝ
  | [], _, f, g => f [] + g []
  | a::w, t, f, g => eval (transitions m t a) (fun e =>
      e.charge + cost m w e.next (fun v => f (e.emit false v)) (fun v => g (e.emit true v)))

/-- Price at the parent alone. -/
def top (m : ℕ) : Word → Mark → ℝ
  | [], _ => 0
  | a::w, t => eval (transitions m t a) (fun e => e.charge + top m w e.next)

/-- One marginal, retaining the physical child index through changes of
direction. This is the recursive scatter operation from the paper. -/
def marginal (m : ℕ) (side : Bool) : Word → Mark → Law Word
  | [], _ => [(1,[])]
  | a::w, t => mix (transitions m t a) (fun e =>
      push (marginal m side w e.next) (e.emit side))

theorem marginal_mass {m : ℕ} (hm : 1 < m) (side : Bool) (w : Word) (t : Mark) :
    mass (marginal m side w t) = 1 := by
  induction w generalizing t with
  | nil => simp [marginal,mass]
  | cons a w ih =>
    rw [marginal,mass_mix]
    simp only [mass_push, ih]
    exact transition_mass hm t a

/-- Signed costs separate at every word length. No restriction on the two
payoff functions is needed. -/
theorem separate (m : ℕ) (w : Word) (t : Mark) (f g : Price) :
    cost m w t f g = top m w t + eval (marginal m false w t) f +
      eval (marginal m true w t) g := by
  induction w generalizing t f g with
  | nil => simp [cost,top,marginal]
  | cons a w ih =>
    rw [cost, top, marginal, marginal, eval_mix, eval_mix, ← eval_add, ← eval_add]
    apply congrArg (eval _)
    funext e
    rw [ih, eval_push, eval_push]
    ring

/-- Subtract the conditional control from the two possible guards. -/
def comparison (m : ℕ) : Law Mark :=
  [(-1, D false),
   (((m:ℝ)-1)/(2*(m:ℝ)-1), E false),
   ((m:ℝ)/(2*(m:ℝ)-1), E true)]

theorem comparison_mass {m : ℕ} (hm : 1 < m) : mass (comparison m) = 0 := by
  have pos : 1 < (m:ℝ) := by exact_mod_cast hm
  have nz : 2*(m:ℝ)-1 ≠ 0 := by linarith
  simp only [mass,comparison,eval_cons,eval_nil,mul_one,add_zero]
  have h : (m:ℝ)-1+m = 2*(m:ℝ)-1 := by ring
  rw [← add_div,h,div_self nz]
  norm_num

/-- The change conditional on entering the extra comparison. -/
def change (m : ℕ) (w : Word) (f g : Price) :=
  Regroup.guardDelta m (cost m w (D false) f g)
    (cost m w (E false) f g) (cost m w (E true) f g)

def topChange (m : ℕ) (w : Word) : ℝ :=
  1 + eval (comparison m) (top m w)

def childChange (m : ℕ) (side : Bool) (w : Word) : Law Word :=
  mix (comparison m) (marginal m side w)

theorem childChange_mass {m : ℕ} (hm : 1 < m) (side : Bool) (w : Word) :
    mass (childChange m side w) = 0 := by
  rw [childChange,mass_mix]
  simp only [marginal_mass hm]
  exact comparison_mass hm

theorem change_separate (m : ℕ) (w : Word) (f g : Price) :
    change m w f g = topChange m w + eval (childChange m false w) f +
      eval (childChange m true w) g := by
  have aux : change m w f g =
      1 + eval (comparison m) (fun t => cost m w t f g) := by
    simp only [change,Regroup.guardDelta,comparison,eval_cons,eval_nil]
    ring
  rw [aux,topChange,childChange,childChange,eval_mix,eval_mix]
  simp only [separate,eval_add]
  ring

/-- A formation prepends a low visit, whose vacant-root saving cancels
from the price difference. A first-visit rule ignores an empty word. -/
inductive Phase | formation | firstVisit

def prepare : Phase → Word → Law Word
  | .formation, w => [(1,L::w)]
  | .firstVisit, [] => []
  | .firstVisit, a::w => [(1,a::w)]

def charge (m : ℕ) (f g : Price) : Phase → Word → ℝ
  | .formation, w => change m (L::w) f g
  | .firstVisit, [] => 0
  | .firstVisit, a::w => change m (a::w) f g

theorem eval_prepare (m : ℕ) (f g : Price) (p : Phase) (w : Word) :
    charge m f g p w = eval (prepare p w) (fun z => change m z f g) := by
  cases p <;> cases w <;> simp [charge,prepare]

def priceChange (m : ℕ) (p : Phase) (π : Law Word) (f g : Price) : ℝ :=
  eval π (charge m f g p)

def rootPrice (m : ℕ) (p : Phase) (π : Law Word) : ℝ :=
  eval (mix π (prepare p)) (topChange m)

def childLaw (m : ℕ) (p : Phase) (π : Law Word) (side : Bool) : Law Word :=
  mix (mix π (prepare p)) (childChange m side)

theorem childLaw_mass {m : ℕ} (hm : 1 < m) (p : Phase) (π : Law Word) (side : Bool) :
    mass (childLaw m p π side) = 0 := by
  rw [childLaw,mass_mix]
  simp only [childChange_mass hm, eval_const, mul_zero]

/-- Both guard prices have a constant and two signed child-word laws,
each of mass zero. This includes arbitrary finite truncations π. -/
theorem marginal_prices {m : ℕ} (hm : 1 < m) (p : Phase) (π : Law Word) :
    mass (childLaw m p π false) = 0 ∧ mass (childLaw m p π true) = 0 ∧
    ∀ f g : Price,
      priceChange m p π f g = rootPrice m p π +
        eval (childLaw m p π false) f + eval (childLaw m p π true) g := by
  refine ⟨childLaw_mass hm _ _ _, childLaw_mass hm _ _ _, ?_⟩
  intro f g
  have e : charge m f g p = fun w => eval (prepare p w) (fun z => change m z f g) :=
    funext (eval_prepare m f g p)
  rw [priceChange, e, ← eval_mix, rootPrice, childLaw, childLaw, eval_mix
      (mix π (prepare p)) (childChange m false),
      eval_mix (mix π (prepare p)) (childChange m true)]
  simp only [change_separate, eval_add]

/-- Any fixed prefix can be priced as part of a signed suffix. The same
formation expense on each suffix drops out when the total mass is zero. -/
theorem cancel_prefix {d : Law Word} (zero : mass d = 0) (f : Price) (pre : Word) (c : ℝ) :
    eval d (fun w => f (pre ++ w) - c) =
      eval (push d (fun w => pre ++ w)) f := by
  simp only [sub_eq_add_neg,eval_add,eval_const,zero,zero_mul,add_zero,eval_push]

def scatter (m : ℕ) (t : Mark) (d : Law Word) (side : Bool) : Law Word :=
  mix d (fun w => marginal m side w t)

theorem scatter_mass {m : ℕ} (hm : 1 < m) (t : Mark) (d : Law Word) (side : Bool) :
    mass (scatter m t d side) = mass d := by
  rw [scatter,mass_mix]
  simp only [marginal_mass hm]
  rfl

theorem scatter_price (m : ℕ) (t : Mark) (d : Law Word) (f g : Price) :
    eval d (fun w => cost m w t f g) =
      eval d (fun w => top m w t) + eval (scatter m t d false) f +
        eval (scatter m t d true) g := by
  simp only [separate, eval_add, scatter, eval_mix]

/-- At formation the three low-call prices all omit the same expected
final comparison, of probability 1/(2m+1). -/
theorem vacancy_cancels {m : ℕ} (hm : 1 < m) (direct e₀ e₁ : ℝ) :
    let saving := 1 / (2*(m:ℝ)+1)
    Regroup.guardDelta m (direct-saving) (e₀-saving) (e₁-saving) =
    Regroup.guardDelta m direct e₀ e₁ := by
  have h := comparison_mass hm
  simp only [mass,comparison,eval_cons,eval_nil,mul_one,add_zero] at h
  dsimp only [Regroup.guardDelta]
  have h' := congrArg (fun u : ℝ => u * (1/(2*(m:ℝ)+1))) h
  linarith only [h']

/-- Prefix laws for a fair child position in an ordinary pool, either
without filtering or after removing the high branch from the low kernel. -/
def previous (m : ℕ) (filtered : Bool) : Law Word :=
  if filtered then
    [(1/2, []), ((m:ℝ)/((m:ℝ)-1)/2, [L]), (-1/((m:ℝ)-1)/2, [H])]
  else [(1/2, []), (1/2, [L])]

theorem previous_eval (m : ℕ) (f : Price) :
    eval (previous m true) f = f [] / 2 + (((m:ℝ) * f [L] - f [H]) / ((m:ℝ)-1)) / 2 := by
  simp only [previous,ite_true,eval_cons,eval_nil]
  ring

theorem previous_mass {m : ℕ} (hm : 1 < m) (filtered : Bool) :
    mass (previous m filtered) = 1 := by
  cases filtered with
  | false => norm_num [mass,previous]
  | true =>
    have pos : 1 < (m:ℝ) := by exact_mod_cast hm
    rw [mass, previous_eval, mul_one, div_self (sub_ne_zero.mpr (ne_of_gt pos))]
    norm_num

def prepend (p d : Law Word) : Law Word :=
  mix p (fun pre => push d (fun w => pre ++ w))

theorem prepend_mass {d : Law Word} (z : mass d = 0) (p : Law Word) :
    mass (prepend p d) = 0 := by
  rw [prepend,mass_mix]
  simp only [mass_push,z,eval_const,mul_zero]

/-- Pricing any mixture of earlier visits is just concatenation, even
if its fixed construction charge depends on the prefix and its weights
are signed. -/
theorem prepend_eval {d : Law Word} (z : mass d = 0)
    (p : Law Word) (f initial : Price) :
    eval (prepend p d) f =
      eval p (fun pre => eval d (fun w => f (pre ++ w) - initial pre)) := by
  rw [prepend,eval_mix]
  simp only [cancel_prefix z]

/-- Perform a full descent through the next ordinary top layer. A prefix
can differ between the two physical children. Each resulting marginal
still has mass zero, so this can be repeated to the height-five boundary. -/
theorem descend {m : ℕ} (hm : 1 < m) (t : Mark) {d : Law Word} (z : mass d = 0)
    (l r : Law Word) (f g : Price) :
    let a := scatter m t d false
    let b := scatter m t d true
    mass (prepend l a) = 0 ∧ mass (prepend r b) = 0 ∧
    eval d (fun w => cost m w t
        (fun u => eval l (fun pre => f (pre ++ u) - f pre))
        (fun v => eval r (fun pre => g (pre ++ v) - g pre))) =
      eval d (fun w => top m w t) + eval (prepend l a) f + eval (prepend r b) g := by
  have ha := (scatter_mass hm t d false).trans z
  have hb := (scatter_mass hm t d true).trans z
  refine ⟨prepend_mass ha l, prepend_mass hb r, ?_⟩
  rw [scatter_price, prepend_eval ha l f f, prepend_eval hb r g g]
  have commute (x y : Law Word) (k : Word → Word → ℝ) :
      eval x (fun u => eval y (fun p => k u p)) =
      eval y (fun p => eval x (fun u => k u p)) := by
    induction x with
    | nil => simp only [eval_nil, eval_const, mul_zero]
    | cons e x ih =>
      rcases e with ⟨w,u⟩
      have coeff (a : Price) : eval y (fun p => w * a p) = w * eval y a := by
        clear ih
        induction y with
        | nil => simp
        | cons e y i =>
          rcases e with ⟨v,p⟩
          rw [eval_cons,eval_cons,i]
          ring
      simp only [eval_cons,eval_add,coeff,ih]
  rw [commute (scatter m t d false) l, commute (scatter m t d true) r]

end
end HeapBounds.Guard
#print axioms HeapBounds.Guard.marginal_prices
#print axioms HeapBounds.Guard.descend
#print axioms HeapBounds.Guard.vacancy_cancels
