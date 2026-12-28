import HartBasis.SingleLowerCert

/-!
Verification of the packed truth tables, the propositional lower bound,
and its lift to a two-slot schema with equality and a binder.
-/
namespace HartBasis.SingleLower

open Hexagon

theorem covered (x : T Bool) (h : size x ≤ 8) :
    table x ∈ bucket (size x) := by
  induction x with
  | one => exact (show unitSig ∈ bucket 0 by decide +kernel)
  | var i => exact (show ∀ j, varSig j ∈ bucket 1 by decide +kernel) i
  | not x ih =>
    have e : size (.not x) = size x + 1 := by simp [size, lits, negs, Nat.add_assoc]
    rw [e] at h ⊢
    exact closedInv ⟨size x, by omega⟩ _ (ih (by omega))
  | and x y ih jh =>
    have e : size (.and x y) = size x + size y := by simp [size, lits, negs]; omega
    rw [e] at h ⊢
    exact closedMul ⟨size x, by omega⟩ ⟨size y, by omega⟩ h _
      (ih (by omega)) _ (jh (by omega))

/-- Evaluation at a row of the three Boolean tables. -/
def bi (a b : Bool) := 2 * a.toNat + b.toNat

def bread (a b : Bool) (t : Sig) : Bool × Bool × Bool :=
  (t.b.testBit (bi a b), t.i.testBit (bi a b), t.c.testBit (bi a b))

def bprod (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2 && b.2.2)

def binv (a : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (!a.1, a.2.1, true)

theorem correctBool (x : T Bool) (f : Bool → Bool) :
    bread (f false) (f true) (table x) = (bv f x, dv id f x, dv (fun _ => true) f x) := by
  induction x with
  | one =>
    exact (show ∀ a b, bread a b unitSig = (true, true, true) by decide +kernel) _ _
  | var k =>
    cases k
    · exact (show ∀ a b, bread a b (varSig false) = (a, a, a) by decide +kernel) _ _
    · exact (show ∀ a b, bread a b (varSig true) = (b, b, b) by decide +kernel) _ _
  | and x y ih jh =>
    have prod (a b : Bool) (t u : Sig) :
        bread a b (mul t u) = bprod (bread a b t) (bread a b u) := by
      simp [bread, bprod, mul]
    rw [table, prod, ih, jh]
    rfl
  | not x ih =>
    have inc (a b : Bool) (t : Sig) :
        bread a b (inv t) = binv (bread a b t) := by
      have full := (show ∀ i j, Nat.testBit 15 (bi i j) = true by decide +kernel) a b
      simp [bread, binv, inv, full]
    rw [table, inc, ih]
    rfl

/-- The four planes record the principal filters of the interior points
of the hexagon. They distinguish all six values. -/
def planes (x : H) : Bool × Bool × Bool × Bool :=
  (test 1 x, test 2 x, test 3 x, test 4 x)

def hi (a b : H) := 6 * a.val + b.val

def hread (a b : H) (t : Sig) : Bool × Bool × Bool × Bool :=
  (t.p.testBit (hi a b), t.q.testBit (hi a b), t.r.testBit (hi a b), t.s.testBit (hi a b))

def hprod (a b : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2 && b.2.2.2)

def hinv (a : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (!a.1, !(a.1 || a.2.2.2), !a.2.2.1, !(a.2.2.1 || a.2.1))

theorem correctHex (x : T Bool) (v : Bool → H) :
    hread (v false) (v true) (table x) = planes (hv v x) := by
  induction x with
  | one =>
    exact (show ∀ a b, hread a b unitSig = planes 5 by decide +kernel) _ _
  | var k =>
    cases k
    · exact (show ∀ a b, hread a b (varSig false) = planes a by decide +kernel) _ _
    · exact (show ∀ a b, hread a b (varSig true) = planes b by decide +kernel) _ _
  | and x y ih jh =>
    have prod (a b : H) (t u : Sig) :
        hread a b (mul t u) = hprod (hread a b t) (hread a b u) := by
      simp [hread, hprod, mul]
    rw [table, prod, ih, jh, hv]
    exact (show ∀ a b, hprod (planes a) (planes b) = planes (meet a b) by decide +kernel) _ _
  | not x ih =>
    have inc (a b : H) (t : Sig) :
        hread a b (inv t) = hinv (hread a b t) := by
      have full := (show ∀ i j, Nat.testBit 0xfffffffff (hi i j) = true by decide +kernel) a b
      simp [hread, hinv, inv, full]
    rw [table, inc, ih, hv]
    exact (show ∀ a, hinv (planes a) = planes (neg a) by decide +kernel) _

private theorem injectMask : ∀ u v : Fin 16, (∀ a b : Bool,
    u.val.testBit (bi a b) = v.val.testBit (bi a b)) → u.val = v.val := by
  decide +kernel

/-- No cost-eight Boolean identity on two slots separates all three
defective algebras. The three witnesses may use different valuations. -/
theorem projection (x y : T Bool)
    (valid : ∀ f, bv f x = bv f y)
    (failH : ∃ f, hv f x ≠ hv f y)
    (failI : ∃ f, dv id f x ≠ dv id f y)
    (failC : ∃ f, dv (fun _ => true) f x ≠ dv (fun _ => true) f y) :
    9 ≤ size x + size y := by
  by_cases low : 9 ≤ size x + size y
  · exact low
  exfalso
  have cx := covered x (by omega)
  have cy := covered y (by omega)
  have bx := smallMask ⟨size x, by omega⟩ _ cx
  have by' := smallMask ⟨size y, by omega⟩ _ cy
  have b : (table x).b = (table y).b := by
    apply injectMask ⟨_, bx⟩ ⟨_, by'⟩
    intro a b
    let f := fun k : Bool => if k then b else a
    exact (congrArg Prod.fst (correctBool x f)).trans
      ((valid f).trans (congrArg Prod.fst (correctBool y f)).symm)
  have i : (table x).i ≠ (table y).i := by
    obtain ⟨f, bad⟩ := failI
    intro e
    apply bad
    change (bv f x, dv id f x, dv (fun _ => true) f x).2.1 =
      (bv f y, dv id f y, dv (fun _ => true) f y).2.1
    rw [← correctBool, ← correctBool]
    simp only [bread, e]
  have c : (table x).c ≠ (table y).c := by
    obtain ⟨f, bad⟩ := failC
    intro e
    apply bad
    change (bv f x, dv id f x, dv (fun _ => true) f x).2.2 =
      (bv f y, dv id f y, dv (fun _ => true) f y).2.2
    rw [← correctBool, ← correctBool]
    simp only [bread, e]
  obtain ⟨p, q, r, s⟩ :=
    separate ⟨size x, by omega⟩ ⟨size y, by omega⟩ (by simp; omega) _ cx _ cy b i c
  obtain ⟨v, bad⟩ := failH
  apply bad
  apply (show ∀ a b, planes a = planes b → a = b by decide +kernel)
  rw [← correctHex, ← correctHex]
  simp only [hread, p, q, r, s]

/-- Name the two slots using the two Boolean values. -/
def compact (code : Nat → Bool) : F → T Bool
  | .unit | .eqv .. => .one
  | .atom r _ => .var (code r)
  | .meet x y => .and (compact code x) (compact code y)
  | .neg x => .not (compact code x)
  | .ex x => compact code x

theorem compactSize (code : Nat → Bool) (x : F) :
    size (compact code x) = size (erase x) := by
  have aux : lits (compact code x) = lits (erase x) ∧ negs (compact code x) = negs (erase x) := by
    induction x <;> simp_all [compact, erase, lits, negs]
  simp [size, aux]

theorem compactBV (code : Nat → Bool) (x : F) (f : Bool → Bool) :
    bv f (compact code x) = bv (f ∘ code) (erase x) := by
  induction x <;> simp_all [compact, erase, bv]

theorem compactHV (code : Nat → Bool) (decode : Bool → Nat)
    (x : F) (h : slots code decode x) (v : Nat → H) :
    hv (v ∘ decode) (compact code x) = hv v (erase x) := by
  induction x <;> simp_all [slots, compact, erase, hv]

theorem compactDV (code : Nat → Bool) (decode : Bool → Nat)
    (x : F) (h : slots code decode x) (n : Bool → Bool) (f : Nat → Bool) :
    dv n (f ∘ decode) (compact code x) = dv n f (erase x) := by
  induction x <;> simp_all [slots, compact, erase, dv]

theorem projectedLower (x y : F)
    (two : ∃ code decode, slots code decode x ∧ slots code decode y)
    (valid : ∀ f, bv f (erase x) = bv f (erase y))
    (failH : ∃ f, hv f (erase x) ≠ hv f (erase y))
    (failI : ∃ f, dv id f (erase x) ≠ dv id f (erase y))
    (failC : ∃ f, dv (fun _ => true) f (erase x) ≠ dv (fun _ => true) f (erase y)) :
    9 ≤ size (erase x) + size (erase y) := by
  obtain ⟨code, decode, hx, hy⟩ := two
  rw [← compactSize code x, ← compactSize code y]
  apply projection
  · intro f
    rw [compactBV, compactBV, valid]
  · obtain ⟨v, bad⟩ := failH
    exact ⟨v ∘ decode, by rw [compactHV code decode x hx, compactHV code decode y hy]; exact bad⟩
  · obtain ⟨v, bad⟩ := failI
    exact ⟨v ∘ decode, by rw [compactDV code decode x hx, compactDV code decode y hy]; exact bad⟩
  · obtain ⟨v, bad⟩ := failC
    exact ⟨v ∘ decode, by rw [compactDV code decode x hx, compactDV code decode y hy]; exact bad⟩

/-- Hart cost in a chosen equality-forest representative. -/
theorem lower (x y : F)
    (two : ∃ code decode, slots code decode x ∧ slots code decode y)
    (valid : ∀ f, bv f (erase x) = bv f (erase y))
    (failH : ∃ f, hv f (erase x) ≠ hv f (erase y))
    (failI : ∃ f, dv id f (erase x) ≠ dv id f (erase y))
    (failC : ∃ f, dv (fun _ => true) f (erase x) ≠ dv (fun _ => true) f (erase y))
    (eqPos : 0 < edges x + edges y) (exPos : 0 < binders x + binders y) :
    11 ≤ weight x + weight y := by
  have h := projectedLower x y two valid failH failI failC
  rw [splitWeight, splitWeight]
  omega

end HartBasis.SingleLower
