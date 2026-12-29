import HeapBounds.Accounting

/-!
# Adaptive pairing and continuation costs

A sample point can describe a complete run of a comparison program.
A history selects a bijection from sided parent slots to the current children.
Each pair is checked on fibres of the history available before its fill.
There is no independence requirement between pairs or between histories.
All identities use weighted sums, valid even on null fibres.
-/

namespace HeapBounds.Regroup
open Finset Filter
noncomputable section

abbrev RV (Ω : Type) := Ω → ℝ

variable {Ω I J H : Type}

def expect [Fintype Ω] (μ X : RV Ω) : ℝ := ∑ ω, μ ω * X ω

def total [Fintype I] (x : I → RV Ω) : RV Ω := fun ω => ∑ i, x i ω

def onHistory (μ : RV Ω) (obs : Ω → H) (h : H) : RV Ω := by
  classical
  exact fun ω => if obs ω = h then μ ω else 0

def Cond [Fintype Ω] (μ : RV Ω) (obs : Ω → H) (X Y : RV Ω) : Prop :=
  ∀ h, expect (onHistory μ obs h) X = expect (onHistory μ obs h) Y

theorem Cond.expect_eq [Fintype Ω] {μ X Y : RV Ω} {obs : Ω → H}
    (c : Cond μ obs X Y) : expect μ X = expect μ Y := by
  classical
  have decompose (Z : RV Ω) :
      (∑ h ∈ univ.image obs, expect (onHistory μ obs h) Z) = expect μ Z := by
    unfold expect
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    have hw : obs ω ∈ univ.image obs := mem_image_of_mem obs (mem_univ ω)
    simp [onHistory, ite_mul, hw]
  rw [← decompose X, ← decompose Y]
  exact sum_congr rfl (fun h _ => c h)

theorem expect_add [Fintype Ω] (μ X Y : RV Ω) :
    expect μ (X + Y) = expect μ X + expect μ Y := by
  simp only [expect, Pi.add_apply, mul_add, sum_add_distrib]

theorem expect_total [Fintype Ω] [Fintype I] (μ : RV Ω) (x : I → RV Ω) :
    expect μ (total x) = ∑ i, expect μ (x i) := by
  simp only [expect, total, mul_sum]
  rw [sum_comm]

/-- A pairing depending on the recorded history. -/
structure Layer (Ω I J : Type) where
  History : Type
  obs : Ω → History
  slots : History → (J ⊕ J ≃ I)
  /-- Charge at the parent alone for its ordinary fill and future visits. -/
  ordinary : J → RV Ω
  /-- Ordinary fill and continuation for this pair. -/
  control : J → RV Ω
  /-- Actual fill and continuation before adding any new flag. -/
  fill : J → RV Ω
  unmarked : J → RV Ω
  guardChange : J → RV Ω
  flagChange : J → RV Ω

namespace Layer

def childSum (a : Layer Ω I J) (pre : I → RV Ω) (j : J) : RV Ω :=
  fun ω => pre (a.slots (a.obs ω) (.inl j)) ω + pre (a.slots (a.obs ω) (.inr j)) ω

theorem reindex [Fintype I] [Fintype J] (a : Layer Ω I J) (pre : I → RV Ω) :
    total (a.childSum pre) = total pre := by
  funext ω
  have e := (a.slots (a.obs ω)).sum_comp (fun i => pre i ω)
  rw [Fintype.sum_sum_type, ← sum_add_distrib] at e
  exact e

/-- Three tests on one pair and one history. -/
structure Checks [Fintype Ω] (a : Layer Ω I J) (μ : RV Ω)
    (pre : I → RV Ω) (post : J → RV Ω) : Prop where
  routing (j : J) : Cond μ a.obs (a.control j) (a.ordinary j + a.childSum pre j)
  guarded (j : J) :
    Cond μ a.obs (a.fill j + a.unmarked j) (a.control j + a.guardChange j)
  reserved (j : J) :
    Cond μ a.obs (post j) (a.unmarked j + a.flagChange j)

theorem Checks.one [Fintype Ω] {a : Layer Ω I J} {μ : RV Ω}
    {pre : I → RV Ω} {post : J → RV Ω} (c : a.Checks μ pre post) (j : J) :
    Cond μ a.obs (a.fill j + post j)
      (a.ordinary j + a.childSum pre j + a.guardChange j + a.flagChange j) := by
  intro h
  have p := c.routing j h
  have q := c.guarded j h
  have r := c.reserved j h
  simp only [expect_add] at p q r ⊢
  linarith

/-- Aggregate cancellation for an arbitrary adaptive pairing. -/
theorem Checks.balance [Fintype Ω] [Fintype I] [Fintype J]
    {a : Layer Ω I J} {μ : RV Ω} {pre : I → RV Ω} {post : J → RV Ω}
    (c : a.Checks μ pre post) :
    expect μ (total a.fill) + expect μ (total post) =
      expect μ (total a.ordinary) + expect μ (total pre) +
      expect μ (total a.guardChange) + expect μ (total a.flagChange) := by
  have h := sum_congr (s₁ := (univ : Finset J)) rfl
    (fun j _ => (c.one j).expect_eq)
  rw [← a.reindex pre]
  simp only [expect_add, sum_add_distrib] at h
  simp only [expect_total]
  exact h

end Layer


/-- Frontiers for the three adaptive layers. The index of a child is its
slot before the next permutation. The layer pairing selects those slots.
The common upper charge is included at all four frontiers. -/
structure Chain (Ω : Type) where
  roots : ℕ
  lower : RV Ω
  upper : RV Ω
  History5 : Type
  obs5 : Ω → History5
  neutral5 : Fin (roots*8) → RV Ω
  flag5 : Fin (roots*8) → RV Ω
  p5 : Fin (roots*8) → RV Ω
  p6 : Fin (roots*4) → RV Ω
  p7 : Fin (roots*2) → RV Ω
  p8 : Fin roots → RV Ω
  six   : Layer Ω (Fin (roots*8)) (Fin (roots*4))
  seven : Layer Ω (Fin (roots*4)) (Fin (roots*2))
  eight : Layer Ω (Fin (roots*2)) (Fin roots)

namespace Chain

/-- Normalisation may be incorporated into μ. No equalities between
aggregate frontier costs are fields of the certificate. -/
structure Checks [Fintype Ω] (c : Chain Ω) (μ : RV Ω) : Prop where
  five (i : Fin (c.roots*8)) :
    Cond μ c.obs5 (c.p5 i) (c.neutral5 i + c.flag5 i)
  six : c.six.Checks μ c.p5 c.p6
  seven : c.seven.Checks μ c.p6 c.p7
  eight : c.eight.Checks μ c.p7 c.p8

def paid (c : Chain Ω) : RV Ω :=
  c.lower + total c.six.fill + total c.seven.fill + total c.eight.fill

/-- The future ordinary parent charges are replaced one layer at a time
by actual fill costs and the remaining continuation prices. -/
def ledger [Fintype Ω] (c : Chain Ω) (μ : RV Ω) : Ledger where
  base := expect μ (c.lower + c.upper + total c.six.ordinary +
    total c.seven.ordinary + total c.eight.ordinary + total c.neutral5)
  f5 := expect μ (c.lower + c.upper + total c.six.ordinary +
    total c.seven.ordinary + total c.eight.ordinary + total c.p5)
  f6 := expect μ (c.lower + c.upper + total c.six.fill +
    total c.seven.ordinary + total c.eight.ordinary + total c.p6)
  f7 := expect μ (c.lower + c.upper + total c.six.fill +
    total c.seven.fill + total c.eight.ordinary + total c.p7)
  f8 := expect μ (c.paid + (c.upper + total c.p8))
  a5 := expect μ (total c.flag5)
  g6 := expect μ (total c.six.guardChange)
  g7 := expect μ (total c.seven.guardChange)
  g8 := expect μ (total c.eight.guardChange)
  a6 := expect μ (total c.six.flagChange)
  a7 := expect μ (total c.seven.flagChange)
  a8 := expect μ (total c.eight.flagChange)

variable [Fintype Ω] {c : Chain Ω} {μ : RV Ω} {k : ℕ}

theorem Checks.start (hc : c.Checks μ) :
    expect μ (total c.p5) = expect μ (total c.neutral5) + expect μ (total c.flag5) := by
  simp only [expect_total, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by simpa only [expect_add] using (hc.five i).expect_eq)

theorem equations (hc : c.Checks μ) :
    let l := c.ledger μ
    l.f5 = l.base + l.a5 ∧
    l.f6 = l.f5 + l.g6 + l.a6 ∧
    l.f7 = l.f6 + l.g7 + l.a7 ∧
    l.f8 = l.f7 + l.g8 + l.a8 := by
  simp only [ledger, paid, expect_add]
  exact ⟨by linarith only [hc.start], by linarith only [hc.six.balance],
    by linarith only [hc.seven.balance], by linarith only [hc.eight.balance]⟩

theorem valid (hc : c.Checks μ)
    (realized : ∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧ mean s.keys.length p = (c.ledger μ).f8 * (2:ℝ)^k) :
    (c.ledger μ).valid k := by
  obtain ⟨a,b,d,e⟩ := equations hc
  exact ⟨a,b,d,e,realized⟩

end Chain

/-- A finite history model whose ledger is computed from per-pair laws. -/
def Accounted (L : Ledger) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : RV Ω) (c : Chain Ω), c.Checks μ ∧ c.ledger μ = L

theorem Accounted.valid {L : Ledger} {k : ℕ} (h : Accounted L)
    (realized : ∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧ mean s.keys.length p = L.f8 * (2:ℝ)^k) :
    L.valid k := by
  obtain ⟨Ω,fin,μ,c,hc,rfl⟩ := h
  exact Chain.valid hc realized


/-- Uniform rank assignments, also divided by the tree normalisation.
All costs in the local equations can therefore count the actual comparisons. -/
def rankWeight (n k : ℕ) : RV (Ranks n) :=
  fun _ => (1 / (Fintype.card (Ranks n) : ℝ)) / (2:ℝ)^k

def rankCost (n : ℕ) (p : Prog) : RV (Ranks n) :=
  fun σ => ((p.cost (value σ) : ℕ) : ℝ)

theorem rankCost_eq (n k : ℕ) (p : Prog) :
    mean n p = expect (rankWeight n k) (rankCost n p) * (2:ℝ)^k := by
  simp only [mean, rankWeight, expect, rankCost, ← mul_sum]
  have h : (0:ℝ) < (Fintype.card (Ranks n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Ranks n)
  field_simp

/-- It suffices to identify the actual cost on each rank assignment and
check the ordinary upper continuation on each final history. -/
theorem Chain.valid_of_run {s : Tree} {p : Prog} {k : ℕ}
    {c : Chain (Ranks s.keys.length)}
    (hs : Perfect k s) (hf : Fits s.keys.length s) (hp : Good s.keys.length s p)
    (hc : c.Checks (rankWeight s.keys.length k))
    {H₈ : Type} (obs₈ : Ranks s.keys.length → H₈) (tailCost : RV (Ranks s.keys.length))
    (runCost : ∀ σ, rankCost s.keys.length p σ = c.paid σ + tailCost σ)
    (upper : Cond (rankWeight s.keys.length k) obs₈ tailCost (c.upper + total c.p8)) :
    (c.ledger (rankWeight s.keys.length k)).valid k := by
  apply Chain.valid hc
  refine ⟨s,p,hs,hf,hp,?_⟩
  rw [rankCost_eq s.keys.length k p]
  have d : rankCost s.keys.length p = c.paid + tailCost := funext runCost
  simp only [ledger, d, expect_add, upper.expect_eq]


section Words

variable {W : Type} [Fintype W] [Fintype Ω]

theorem Cond.add {μ X X' Y Y' : RV Ω} {obs : Ω → H}
    (a : Cond μ obs X X') (b : Cond μ obs Y Y') :
    Cond μ obs (X + Y) (X' + Y') := by
  intro h
  rw [expect_add, expect_add, a h, b h]

/-- Multiplication by a scalar known when the sample history is read. -/
theorem Cond.history_mul {μ X Y : RV Ω} {obs : Ω → H} (a : Cond μ obs X Y)
    (d : H → ℝ) :
    Cond μ obs (fun ω => X ω * d (obs ω)) (fun ω => Y ω * d (obs ω)) := by
  classical
  intro h
  have pull (Z : RV Ω) :
      expect (onHistory μ obs h) (fun ω => Z ω * d (obs ω)) =
        expect (onHistory μ obs h) Z * d h := by
    rw [expect, expect, sum_mul]
    apply sum_congr rfl
    intro ω _
    by_cases e : obs ω = h <;> simp [onHistory, e, mul_assoc]
  rw [pull X, pull Y, a h]

theorem Cond.dot {μ : RV Ω} {obs : Ω → H} {X Y : W → RV Ω}
    (a : ∀ w, Cond μ obs (X w) (Y w)) (d : H → W → ℝ) :
    Cond μ obs (fun ω => ∑ w, X w ω * d (obs ω) w)
      (fun ω => ∑ w, Y w ω * d (obs ω) w) := by
  intro h
  change expect _ (total (fun w ω => X w ω * d (obs ω) w)) =
    expect _ (total (fun w ω => Y w ω * d (obs ω) w))
  rw [expect_total, expect_total]
  exact sum_congr rfl (fun w _ => (a w).history_mul (fun z => d z w) h)

/-- A joint kernel evaluated on an additive charge needs only its marginals.
Neither product structure nor positivity is needed, so this applies to
the signed expansions of guard kernels as well. -/
theorem joint_cost (q : W → W → ℝ) (x y : W → ℝ) :
    (∑ u, ∑ v, q u v * (x u + y v)) =
    (∑ u, (∑ v, q u v) * x u) + ∑ v, (∑ u, q u v) * y v := by
  simp only [mul_add, sum_add_distrib, sum_mul]
  rw [sum_comm (f := fun u v => q u v * y v)]

namespace Layer

/-- Joint law of two child words. A parent experiment may already have
averaged over part of its randomness. A single realised pair of words is
encoded by a point mass. The price of each child is allowed to depend on
the full current history. -/
structure Words (a : Layer Ω I J) (W : Type) where
  target : W → ℝ
  price : a.History → I → W → ℝ
  pair : J → W → W → RV Ω
  top : J → RV Ω

namespace Words

variable {a : Layer Ω I J}

def potential (d : Words a W) (i : I) : RV Ω :=
  fun ω => ∑ w, d.target w * d.price (a.obs ω) i w

def left (d : Words a W) (j : J) (u : W) : RV Ω :=
  fun ω => ∑ v, d.pair j u v ω

def right (d : Words a W) (j : J) (v : W) : RV Ω :=
  fun ω => ∑ u, d.pair j u v ω

def valueAt (d : Words a W) (s : J ⊕ J) (h : a.History) (w : W) : ℝ :=
  d.price h (a.slots h s) w

def children (d : Words a W) (j : J) : RV Ω :=
  fun ω => ∑ u, ∑ v, d.pair j u v ω *
    (d.valueAt (.inl j) (a.obs ω) u + d.valueAt (.inr j) (a.obs ω) v)

/-- Proof of the regrouping identity for a pair. The assumptions are
the root charge, the local kernel decomposition and the two marginal
word laws. They do not prescribe how the two words are correlated. -/
theorem routing (d : Words a W) (μ : RV Ω) (j : J)
    (decomp : Cond μ a.obs (a.control j) (d.top j + d.children j))
    (root : Cond μ a.obs (d.top j) (a.ordinary j))
    (leftLaw : ∀ u, Cond μ a.obs (d.left j u) (fun _ => d.target u))
    (rightLaw : ∀ v, Cond μ a.obs (d.right j v) (fun _ => d.target v)) :
    Cond μ a.obs (a.control j) (a.ordinary j + a.childSum d.potential j) := by
  have sides := (Cond.dot leftLaw (d.valueAt (.inl j))).add
    (Cond.dot rightLaw (d.valueAt (.inr j)))
  have rewriteChildren : d.children j =
      (fun ω => ∑ u, d.left j u ω * d.valueAt (.inl j) (a.obs ω) u) +
      (fun ω => ∑ v, d.right j v ω * d.valueAt (.inr j) (a.obs ω) v) := by
    funext ω
    exact joint_cost (fun u v => d.pair j u v ω)
      (d.valueAt (.inl j) (a.obs ω)) (d.valueAt (.inr j) (a.obs ω))
  rw [rewriteChildren] at decomp
  intro h
  exact (decomp h).trans (root.add sides h)

end Words
end Layer
end Words


section Guard

variable [Fintype Ω]

/-- The price conditional on entering the extra comparison, including its
unit cost. The two child sizes after deletion of the winner are m-1 and m. -/
def guardDelta (m : ℕ) (direct e₀ e₁ : ℝ) : ℝ :=
  1 - direct + ((m:ℝ)-1)/(2*(m:ℝ)-1) * e₀ + (m:ℝ)/(2*(m:ℝ)-1) * e₁

/-- Convert conditional branch masses and conditional mean charges to the
single-pair correction. Typically enter and the two branch weights are
indicators. For a first visit, enter vanishes on an empty word. The common
charge includes any comparisons on which both policies agree. -/
theorem guard_split {μ : RV Ω} {obs : Ω → H}
    (m : ℕ) (direct e₀ e₁ : H → ℝ)
    (enter branch₀ branch₁ common actual control : RV Ω)
    (p₀ : Cond μ obs branch₀
      (fun ω => enter ω * (((m:ℝ)-1)/(2*(m:ℝ)-1))))
    (p₁ : Cond μ obs branch₁
      (fun ω => enter ω * ((m:ℝ)/(2*(m:ℝ)-1))))
    (alt : Cond μ obs actual (common + enter +
      (fun ω => branch₀ ω * e₀ (obs ω)) + (fun ω => branch₁ ω * e₁ (obs ω))))
    (ref : Cond μ obs control (common + (fun ω => enter ω * direct (obs ω)))) :
    Cond μ obs actual (control + (fun ω => enter ω *
      guardDelta m (direct (obs ω)) (e₀ (obs ω)) (e₁ (obs ω)))) := by
  intro h
  have h₀ := p₀.history_mul e₀ h
  have h₁ := p₁.history_mul e₁ h
  have rewritePrice :
      (fun ω => enter ω * guardDelta m (direct (obs ω)) (e₀ (obs ω)) (e₁ (obs ω))) +
        (fun ω => enter ω * direct (obs ω)) =
      enter + (fun ω => enter ω * (((m:ℝ)-1)/(2*(m:ℝ)-1)) * e₀ (obs ω)) +
        (fun ω => enter ω * ((m:ℝ)/(2*(m:ℝ)-1)) * e₁ (obs ω)) := by
    funext ω
    simp only [Pi.add_apply, guardDelta]
    ring
  have price := congrArg (expect (onHistory μ obs h)) rewritePrice
  have ax := alt h
  have bx := ref h
  simp only [expect_add] at ax bx price ⊢
  linarith only [h₀,h₁,ax,bx,price]

end Guard

end
end HeapBounds.Regroup
