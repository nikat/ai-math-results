import HeapBounds.PairingSources

/-! Invariance of the pair corrections under admissible storage order. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}
open Upper Upper.Wake
namespace Exposure
variable {l : Upper.Layout a} (D : Turn l)

variable (o : OrderLaw a)

def PairTest (g : a.Pair → ℝ) :=
  ∀ ⦃i j x y⦄, o.pattern.known i x → o.pattern.known j y → g (i,j) = g (x,y)

def FilterTest (b : a.Pair → Bool) :=
  ∀ ⦃i j x y⦄, o.pattern.known i x → o.pattern.known j y → b (i,j) = b (x,y)

def Compatible := ∀ ⦃x y⦄, o.pattern.state x y →
    Agree o.pattern.state (D.action x) (D.action y)

variable {o D} {g : a.Pair → ℝ} {b : a.Pair → Bool}

theorem word (o : OrderLaw a) {k : ℕ} (hn : 1 < n) (hv : v+2+1 ≤ visitBound k)
    (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k) (phase : Guard.Phase) (w : Routing.Word) :
    PairTest o (fun i => Routed.test a o.empty hv hc phase i w) := by
  intro i j x y hx hy
  dsimp only [Routed.test]
  rw [a.diff o.empty hn,a.diff o.empty hn]
  have e (r s : a.Known) (h : o.pattern.known r s) :
      a.pay o.empty (.inl r) = a.pay o.empty (.inl s) :=
    funext fun t => o.quote t (.l h)
  change Guard.charge n (a.pay o.empty (.inl i)) (a.pay o.empty (.inl j)) phase (letters w) =
    Guard.charge n (a.pay o.empty (.inl x)) (a.pay o.empty (.inl y)) phase (letters w)
  rw [e i x hx,e j y hy]

theorem stable_extra (h : Compatible D o) (hb : FilterTest o b) (hf : PairTest o g) :
    o.both (D.extra b g) := by
  intro i j x y h₁ h₂
  apply (h h₁).eval
  intro r s h₃
  cases h₃ with
  | r _ => rfl
  | l u =>
    cases h₂ with
    | r _ => rfl
    | l t => simp only [bonus,hb u t,hf u t]

theorem stable_reward (h : Compatible D o) (hb : FilterTest o b) (hf : PairTest o g) :
    o.both (D.reward b g) := by
  intro i j x y h₁ h₂
  unfold Turn.reward
  rw [stable_extra h hb hf h₁ h₂,stable_extra h hb hf h₂ h₁]

theorem expose_ok {r : Pattern a} {x y : a.Next} (e : r.output x y) :
    Agree r.output (expose a x) (expose a y) := by
  cases e with
  | l t => exact (Agree.same (.l t)).lift (p:=by decide)
  | r t =>
    cases t with
    | u i j => exact ((Agree.same (.l (.d i j))).mix (Agree.same (.l (.d j i))) _).tests _
    | rev i j => exact ((Agree.same (.l (.d i j))).swap (Agree.same (.l (.d j i)))).tests _
    | q i j => exact (Agree.same (.r (.q i j))).lift (p:=by decide)

theorem turn5_ok : Compatible turn5 o5 := fun _ _ h => expose_ok (r:=r31) h
theorem turn6_ok : Compatible turn6 o6 := fun _ _ h => expose_ok (r:=o5.pattern) h
theorem turn7_ok : Compatible turn7 o7 := fun _ _ h => expose_ok (r:=o6.pattern) h

end Exposure
end
end HeapBounds.Inventory.Pairing
