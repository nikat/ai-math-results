import DualColoring.UniformCompact

/-!
# Recursive arithmetic with no large field tables

Only the base field's two four-word tables are retained. A level stores
the previous operator, order and parameter. It computes the requested sum
or product only, sharing the high-coordinate product between both outputs.
The metered operation returns both its code and the sum of charges over the
actual recursive calls.

The second component of lazyField budgets setup plus one scalar operation
at the constructed level, including every nested operation. No enumeration
of that level is needed.
-/

attribute [local irreducible] DualColoring.Binary.sampleField

namespace DualColoring.Uniform
open Binary RAM.Word

structure Layer where
  q : Nat
  zero : Nat
  one : Nat
  d : Nat
  call : Bool → Nat → Nat → Nat × Nat
  setup : Nat
  price : Nat

namespace Layer

def view (L : Layer) : Engine :=
  ⟨⟨L.q,fun b i j => (L.call b i j).1⟩,L.zero,L.one⟩

/-- The four steps of the base call are table choice, one multiplication,
one addition and a table read. The initial charge includes the target,
the base descriptors, eight table entries and the termination test. -/
def base : Layer :=
  ⟨seed.tab.q,seed.zero,seed.one,seed.d,
    fun b i j => (lookup seed.tab b i j,4),40,4⟩

/-- A non-base call budgets 64 local steps for address arithmetic, validity
and mode tests, coordinate splits and packing, parameter access and call
control. The nested charges are accumulated separately. -/
def compute (L : Layer) (b : Bool) (i j : Nat) : Nat × Nat :=
  let q := L.q
  let r := q*q
  let k := address r i j
  if k < r*r then
    let x := k / r
    let y := k % r
    let u := x / q
    let v := x % q
    let s := y / q
    let t := y % q
    if b then
      let h := L.call true v t
      let a := L.call true u s
      let c := L.call true L.d h.1
      let lo := L.call false a.1 c.1
      let e := L.call true u t
      let f := L.call true v s
      let g := L.call false e.1 f.1
      let hi := L.call false g.1 h.1
      (address q lo.1 hi.1,64+h.2+a.2+c.2+lo.2+e.2+f.2+g.2+hi.2)
    else
      let lo := L.call false u s
      let hi := L.call false v t
      (address q lo.1 hi.1,64+lo.2+hi.2)
  else (0,64)

/-- A descriptor and its transition take 32 steps. Multiplication makes
five smaller products and three smaller sums. Addition makes two sums. -/
def raise (L : Layer) : Layer :=
  ⟨L.q*L.q,address L.q L.zero L.zero,address L.q L.one L.zero,
    address L.q L.zero L.d,compute L,L.setup+32,64+8*L.price⟩

def Priced (L : Layer) : Prop := ∀ b i j, (L.call b i j).2 ≤ L.price

theorem base_priced : Priced base := fun _ _ _ => Nat.le_refl _

theorem raise_priced (L : Layer) (h : Priced L) : Priced L.raise := by
  intro b i j
  simp only [raise,compute]
  split
  · split
    · have bound {a b c d e f g h : Nat}
          (ha : a ≤ L.price) (hb : b ≤ L.price) (hc : c ≤ L.price) (hd : d ≤ L.price)
          (he : e ≤ L.price) (hf : f ≤ L.price) (hg : g ≤ L.price) (hh : h ≤ L.price) :
          64+a+b+c+d+e+f+g+h ≤ 64+8*L.price := by omega
      exact bound (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)
        (h _ _ _) (h _ _ _) (h _ _ _) (h _ _ _)
    · have bound {a b : Nat} (ha : a ≤ L.price) (hb : b ≤ L.price) :
          64+a+b ≤ 64+8*L.price := by omega
      exact bound (h _ _ _) (h _ _ _)
  · exact Nat.le_add_right _ _

/-- Agreement includes arbitrary arguments to the total word operation.
No bound on i or j is needed in the simulation. -/
structure Models (L : Layer) (W : CodeField) : Prop where
  order : L.q = W.tab.q
  zero : L.zero = W.zero
  one : L.one = W.one
  d : L.d = W.d
  eq : ∀ b i j, (L.call b i j).1 = lookup W.tab b i j

theorem base_models : Models base seed := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩

theorem Models.view_eq {L : Layer} {W : CodeField} (h : Models L W) : L.view = direct W := by
  have eq : (fun b i j => (L.call b i j).1) = lookup W.tab := by
    funext b i j
    exact h.eq b i j
  rw [view, direct, h.order, h.zero, h.one, eq]

theorem Models.raise_eq {L : Layer} {W : CodeField} (h : Models L W) :
    Models L.raise (grow W).1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact congrArg (fun n => n*n) h.order
  · simp only [raise,grow,h.order,h.zero]
  · simp only [raise,grow,h.order,h.zero,h.one]
  · simp only [raise,grow,h.order,h.zero,h.d]
  · intro b i j
    rw [← deferred_lookup]
    cases b <;>
      simp only [raise,compute,h.order,h.d,h.eq,deferredOp,Bool.false_eq_true,↓reduceIte] <;>
      split <;> rfl

def descend (target : Nat) : Nat → Layer → Layer
  | 0,L => L
  | k+1,L => if L.q < target then descend target k L.raise else L

theorem descend_priced (target k : Nat) (L : Layer) (h : Priced L) :
    Priced (descend target k L) := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    rw [descend]
    split
    · exact ih _ (raise_priced L h)
    · exact h

theorem descend_models (target k : Nat) {L : Layer} {W : CodeField} (h : Models L W) :
    Models (descend target k L) (climb target k W).1 := by
  induction k generalizing L W with
  | zero => exact h
  | succ k ih =>
    rw [descend,climb,h.order]
    split
    · exact ih h.raise_eq
    · exact h

/-- Once q is at least sixteen, squaring the order absorbs all eight
children and the fixed charge at the next level. The last expansion is
charged against its parent order, which is below the target. -/
theorem descend_bound (target k : Nat) (L : Layer) (lo : 16 ≤ L.q)
    (order : L.setup + L.price ≤ 64*L.q) (last : L.setup + L.price ≤ 512*target) :
    (descend target k L).setup + (descend target k L).price ≤ 512*target := by
  induction k generalizing L with
  | zero => exact last
  | succ k ih =>
    rw [descend]
    split
    · have grow : 16 * L.q ≤ L.q * L.q := Nat.mul_le_mul_right _ lo
      apply ih
      · change 16 ≤ L.q*L.q
        omega
      · simp only [raise]
        omega
      · simp only [raise]
        omega
    · exact last

theorem start_bound (target k : Nat) (ht : 16 ≤ target) (hk : 2 ≤ k) :
    (descend target k base).setup + (descend target k base).price ≤ 512*target := by
  obtain ⟨l,hl⟩ : ∃ l, k = l+1+1 := ⟨k-2,by omega⟩
  have h2 : base.q < target := by change 2 < target; omega
  have h4 : base.raise.q < target := by change 4 < target; omega
  rw [hl,descend,if_pos h2,descend,if_pos h4]
  exact descend_bound target l base.raise.raise (Nat.le_refl _)
    (by decide) (by change 936 ≤ 512*target; omega)

/-- A level doubles the number of field bits. The fixed additive slack
absorbs every transition charge, giving a cubic bound in that bit count. -/
theorem descend_bits (target k : Nat) {L : Layer} {S : Supply}
    (ord : L.q = S.values.length)
    (h : L.setup + L.price + 16 ≤ 64 * S.bits^3) :
    (descend target k L).setup + (descend target k L).price + 16 ≤
      64 * (ensure target k S).bits^3 := by
  induction k generalizing L S with
  | zero => exact h
  | succ k ih =>
    rw [descend,ord,ensure]
    split
    · refine ih ?_ ?_
      · rw [extend_length,← ord]
        rfl
      · change L.setup+32+(64+8*L.price)+16 ≤ 64*(S.bits+S.bits)^3
        rw [show 64*(S.bits+S.bits)^3 = 8*(64*S.bits^3) by grind]
        omega
    · exact h

end Layer

def lazyLevel (n : Nat) : Layer :=
  let target := (n+1)*128
  Layer.descend target target Layer.base

def lazyField (n : Nat) : Engine × Nat :=
  let L := lazyLevel n
  (L.view,L.setup+L.price)

theorem lazy_direct (n : Nat) : (lazyField n).1 = direct (generate n).1 := by
  simp only [lazyField,lazyLevel,generate]
  exact (Layer.descend_models ((n+1)*128) ((n+1)*128) Layer.base_models).view_eq

theorem lazy_eq (n : Nat) : (lazyField n).1 = engine (sampleField n) := by
  rw [lazy_direct,generate_eq,direct_rep]

theorem lazy_priced (n : Nat) : (lazyLevel n).Priced :=
  Layer.descend_priced ((n+1)*128) ((n+1)*128) Layer.base Layer.base_priced

theorem lazy_bits (n : Nat) : (lazyField n).2 ≤ 64*(sampleField n).bits^3 := by
  have h := Layer.descend_bits ((n+1)*128) ((n+1)*128) (L := Layer.base) (S := start)
    rfl (by decide)
  simp only [lazyField,lazyLevel,sampleField,Nat.mul_comm 128 (n+1)]
  exact Nat.le_trans (Nat.le_add_right _ 16) h

/-- The bound covers linear setup in the number of levels together with
one full recursive operation. The result word agrees with the public ALU. -/
theorem lazy_charge (n : Nat) (b : Bool) (i j : Nat) :
    let L := lazyLevel n
    (L.call b i j).1 = alu (lazyField n).1.tab b i j ∧
      L.setup + (L.call b i j).2 ≤ (lazyField n).2 := by
  exact ⟨rfl,Nat.add_le_add_left (lazy_priced n b i j) _⟩

theorem lazy_bound (n : Nat) : (lazyField n).2 ≤ 2^16*(n+1)^1 := by
  simp only [lazyField,lazyLevel]
  refine Nat.le_trans (Layer.start_bound ((n+1)*128) ((n+1)*128) (by omega) (by omega)) ?_
  rw [Nat.pow_one]
  omega

end DualColoring.Uniform
