import HeapBounds.Terminal
import HeapBounds.SerialStart

/-! At the eight remaining sources an input is either already directed,
or it is a pair whose winner is not exposed yet. Exposing the latter
costs exactly one comparison on any nonempty word. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData Unique.Short
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option Elab.async false

abbrev Two := S31 × S31

def project : thirtyOne.Next → Law
  | .inl (.d x y) => Dist.point (x,y)
  | .inr (.u x y) => Dist.fair (x,y) (y,x)
  | _ => Dist.point (dummy,dummy)

def unexposed : Source → Bool
  | .low | .nine | .pool => true
  | _ => false

def observe (w : Guard.Word) (t : Two) := run5.quote (known t.1 t.2) w
def projected (s : Source) : Law := (inputs s).bind project

def ExactSource (s : Source) :=
  ∀ w, plainCost (inputs s) w = (projected s).eval (observe w) +
    if unexposed s then debit w else 0

theorem restrict {S : Type} (d : Dist S) (p : S → Bool) (hp : 0 < d.probability p)
    (f g : S → ℝ) (h : ∀ x, p x = true → f x = g x) :
    (d.given p).eval f = (d.given p).eval g := by
  apply mul_right_cancel₀ hp.ne'
  rw [Dist.given_eval _ _ hp,Dist.given_eval _ _ hp]
  apply congrArg d.eval
  funext x
  by_cases hx : p x = true
  · rw [h x hx]
  · simp [Dist.indicator,hx]

theorem on_U (d : Dist layer5.S) (p : layer5.S → Bool) (hp : 0 < d.probability p)
    (good : ∀ x, p x = true → ∃ a b, x = thirtyOne.unknown a b) (w : Guard.Word) :
    plainCost (d.given p) w = ((d.given p).bind project).eval (observe w) + debit w := by
  rw [← sub_eq_iff_eq_add,plainCost,← (d.given p).const (debit w),← Dist.sub]
  apply restrict d p hp _ (fun x => (project x).eval (observe w))
  intro x hx
  obtain ⟨a,b,rfl⟩ := good x hx
  exact (ordered_eq a b w).symm

theorem on_D {S : Type} (d : Dist S) (p : S → Bool) (hp : 0 < d.probability p)
    (g : S → layer5.S) (good : ∀ x, p x = true → ∃ a b, g x = known a b)
    (w : Guard.Word) :
    plainCost ((d.given p).map g) w =
      (((d.given p).map g).bind project).eval (observe w) + 0 := by
  rw [add_zero]
  apply restrict d p hp (fun x => run5.quote (g x) w) (fun x => (project (g x)).eval (observe w))
  intro x hx
  obtain ⟨a,b,e⟩ := good x hx
  rw [e]
  rfl

theorem left_shape (i : ℕ) (hi : i ≤ 1) (x : thirtyOne.Directed)
    (h : Dist.eqClass exposureClass i x = true) : ∃ a b, Sum.inl x = known a b := by
  cases x with
  | d a b => exact ⟨a,b,rfl⟩
  | e b x y =>
    change (2 == i) = true at h
    have := eq_of_beq h
    omega

theorem right_shape (i : ℕ) (hi : i ≤ 1) (x : thirtyOne.Directed)
    (h : Dist.eqClass losingClass i x = true) : ∃ a b, Sum.inl x = known a b := by
  cases x with
  | d a b => exact ⟨a,b,rfl⟩
  | e b x y =>
    change (2 == i) = true at h
    have := eq_of_beq h
    omega

theorem exact (s : Source) (ho : s ≠ .oriented) (hs : s ≠ .safe) : ExactSource s := by
  intro w
  cases s with
  | oriented => exact False.elim (ho rfl)
  | safe => exact False.elim (hs rfl)
  | low =>
    have h : 0 < law63.probability scoreX := by rw [scoreX_probability]; norm_num [Pricing.x]
    exact on_U law63 scoreX h low_shape w
  | nine =>
    have h : 0 < law63.probability scoreZ := by rw [scoreZ_probability]; norm_num [Pricing.z]
    apply on_U law63 scoreZ h _ w
    intro x hx
    rcases x with z | (⟨a,b⟩|⟨a,b⟩)
    · contradiction
    · exact ⟨a,b,rfl⟩
    · contradiction
  | pool =>
    have h : 0 < law63.probability scoreV := by
      rw [scoreV_probability]; norm_num [Pricing.v,Pricing.t,Pricing.x,Pricing.z]
    exact on_U law63 scoreV h active w
  | directed =>
    have h : 0 < law63.probability highPrefix := by rw [highPrefix_probability]; norm_num
    apply on_D law63 highPrefix h (fun x => .inl (asKnown layer5 default63 x)) _ w
    intro x hx
    rcases x with (⟨a,b⟩|⟨i,a,b⟩)|z
    · exact ⟨a,b,rfl⟩
    · contradiction
    · contradiction
  | left0 =>
    have h : 0 < orientedV.probability (Dist.eqClass exposureClass 0) := by
      rw [Stake.classes.l0]; norm_num [l₀]
    exact on_D _ _ h Sum.inl (left_shape 0 (by decide)) w
  | left1 =>
    have h : 0 < orientedV.probability (Dist.eqClass exposureClass 1) := by
      rw [Stake.classes.l1]; norm_num [l₁]
    exact on_D _ _ h Sum.inl (left_shape 1 (by decide)) w
  | right0 =>
    have h : 0 < high5.probability (Dist.eqClass losingClass 0) := by
      rw [Stake.classes.r0]; norm_num [r₀]
    exact on_D _ _ h Sum.inl (right_shape 0 (by decide)) w
  | right1 =>
    have h : 0 < high5.probability (Dist.eqClass losingClass 1) := by
      rw [Stake.classes.r1]; norm_num [r₁]
    exact on_D _ _ h Sum.inl (right_shape 1 (by decide)) w

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.exact
