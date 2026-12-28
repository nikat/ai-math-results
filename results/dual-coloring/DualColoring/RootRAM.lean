import DualColoring.RowSetupRAM
import DualColoring.SelectRAM
import DualColoring.CellRAM

/-!
# A shared program for arbitrary graphs of one residual shape

All vertices use the full range of t coordinates. Inactive positions are
assigned the identity multiplier, so no instruction address depends on an
edge, a tag, or a successful clique test.
-/
namespace DualColoring.RAM
open Lean.Grind Square Circuit

structure Family (Ω F : Type) (N t : Nat) [Field F] where
  ct : ∀ a : F, a+a=0
  values : List F
  nd : values.Nodup
  full : ∀ z, z ∈ values
  G : Ω → Graph
  rank : t ≤ N
  degree : ∀ w v, v < N → (G w).complement.degree (List.range N) v < t
  a : Nat → F
  inj : ∀ i, i < N → ∀ j, j < N → a i = a j → i = j
  f : Ω → Sieve.Edge → F

def rowCost (t q : Nat) := t^2 * (1+q*2) + t^2 * (4*2^t)
def vertexCost (N t q : Nat) :=
  4 * (t+1)^2 * 2^t + (t * (N * (3 * 2^t) + rowCost t q) +
    (t^2 * stageCost t + rowCost t q))

namespace Family
variable {Ω F : Type} [Field F] {N t : Nat} (D : Family Ω F N t)

def slots (v : Fin N) (w : Ω) : Slots (D.G w) v.val N t :=
  makeSlots (D.G w) v.isLt D.rank (D.degree w v v.isLt)

def points (v : Fin N) (w : Ω) := (D.slots v w).points.map D.a

theorem pointCount (v : Fin N) (w : Ω) : (D.points v w).length = t := by
  rw [points, List.length_map, Slots.length]

def setup (w : Ω) := concreteSetup D.ct (D.G w) D.rank (D.degree w) D.a D.inj
def value (w : Ω) := (D.setup w).entry (D.f w)
def output (w : Ω) := (D.setup w).test (D.f w)
def basis (v : Fin N) (w : Ω) := (D.setup w).basis v v.isLt
def seed (v : Fin N) (w : Ω) := (D.basis v w).table ((tower D.ct t).model.y (D.f w))
def factors (v : Fin N) (w : Ω) := (D.basis v w).forward ∘
    previous (D.slots v w) (D.value w)

theorem value_eq (v : Fin N) (w : Ω) :
    D.value w v = (D.basis v w).backward ((tower D.ct t).free.presentation.factor
      (List.range t) (D.factors v w) (D.seed v w)) := by
  let P := (tower D.ct t).free.presentation
  let J := D.slots v w
  let B := D.basis v w
  let prev := fun i => if _ : i < v.val then D.value w i else 0
  let b := B.forward ∘ prev ∘ B.leaf
  have units (i : Nat) (hi : i ∈ J.active) : b i * b i = 1 := by
    apply B.endo.square_one
    have lt := B.below i hi
    simp only [Function.comp_apply,prev,dif_pos lt,value,
      (D.setup w).entry_eq _ _ (Nat.lt_trans lt v.isLt)]
    exact root_square _ _ _ (D.setup w).model.ct ((D.setup w).model.label_square D.a) _
  have eq (i : Nat) : D.factors v w i = if i ∈ J.active then b i else 1 := by
    change B.forward (if i ∈ J.active then D.value w (B.leaf i) else 1) = _
    by_cases hi : i ∈ J.active
    · simp only [if_pos hi,b,Function.comp_apply,prev,dif_pos (B.below _ hi)]
    · rw [if_neg hi,if_neg hi,B.endo.one]
  have e := pad P J.active J.distinct J.small b _ units eq
  rw [← e]
  unfold value
  rw [Setup.entry, dif_pos v.isLt]
  rfl


/-- Scalar data needed for each vertex before the search. -/
structure Ready (A : Mem Ω F) (v : Fin N) : Prop where
  active : ∀ i < t, A.Has (fun w => bit (decide (i ∈ (D.slots v w).active)))
  edges : ∀ i < t+1, ∀ j < t+1, A.Has (fun w =>
    bit (!(D.G w).adj (node (D.slots v w) i) (node (D.slots v w) j)))
  tag : ∀ i < t, A.Has (fun w => D.f w (v.val,slotLeaf (D.slots v w) i))
  sel : ∀ i < t, ∀ u < v.val, ∀ b : Bool, A.Has (fun w =>
    bit (choose (D.slots v w) i u == b))
  point : ∀ i < t, A.Has (fun w => (D.points v w)[i]?.getD 0)

variable {A B : Mem Ω F} {v : Fin N}

theorem Ready.mono {D : Family Ω F N t} (h : D.Ready A v) (e : A ≤ B) : D.Ready B v :=
  ⟨fun _ hi => (h.active _ hi).mono e, fun _ hi _ hj => (h.edges _ hi _ hj).mono e,
    fun _ hi => (h.tag _ hi).mono e, fun _ hi _ hu b => (h.sel _ hi _ hu b).mono e,
    fun _ hi => (h.point _ hi).mono e⟩

def Cache (A : Mem Ω F) (n : Nat) :=
  ∀ u, u < n → Stored D.ct t A (fun w => D.value w u)

theorem Cache.mono {D : Family Ω F N t} {n : Nat} (h : D.Cache A n) (e : A ≤ B) :
    D.Cache B n := fun i hi => (h i hi).mono e

theorem oneFactor (h : D.Ready A v) (cache : D.Cache A v.val) (i : Nat) (hi : i < t) :
    Build A (N * (3 * 2^t) + rowCost t D.values.length) (fun B =>
      Stored D.ct t B (fun w => D.factors v w i)) := by
  have p := select (ct := D.ct) (x := D.value) (D.slots v) i cache (h.sel i hi)
  refine (p.weaken (Nat.mul_le_mul_right _ (Nat.le_of_lt v.isLt))).bind fun B e r => ?_
  have rp := Stored.compilePoints D.ct D.values D.nd D.full r true (D.pointCount v)
    (h.mono e).point
  refine rp.map fun C _ out => ?_
  have eq (w : Ω) : Move.apply (tower D.ct t).free (Move.compile true 0 (D.points v w) []) =
      (D.basis v w).forward :=
    Move.apply_fwd _ ((tower D.ct t).rank.trans (D.pointCount v w).symm)
  simp only [eq] at out
  exact out

theorem vertex (h : D.Ready A v) (cache : D.Cache A v.val) :
    Build A (vertexCost N t D.values.length)
      (fun B => Stored D.ct t B (fun w => D.value w v)) := by
  have init : Build A (4 * (t+1)^2 * 2^t) (fun B => Stored D.ct t B (D.seed v)) :=
    cellsStored (D.slots v) D.ct (f := D.f) h.active h.edges h.tag
  refine init.bind fun B e start => ?_
  have all := Build.batch (List.range t) (N * (3 * 2^t) + rowCost t D.values.length)
    (fun i (C : Mem Ω F) => Stored D.ct t C (fun w => D.factors v w i))
    (fun _ {_ _} g r => r.mono g)
    (fun i hi => D.oneFactor (h.mono e) (cache.mono e) i (List.mem_range.mp hi))
  rw [List.length_range] at all
  refine all.bind fun C g hs => ?_
  have p := (start.mono g).factor (is := List.range t) (b := D.factors v)
    (fun _ hi => List.mem_range.mp hi) hs
  rw [List.length_range] at p
  refine p.bind fun E k r => ?_
  have rp := Stored.compilePoints D.ct D.values D.nd D.full r false (D.pointCount v)
    (((h.mono e).mono g).mono k).point
  refine rp.map fun U _ out => ?_
  have eq (w : Ω) : Move.apply (tower D.ct t).free (Move.compile false 0 (D.points v w) []) =
      (D.basis v w).backward :=
    Move.apply_bwd _ ((tower D.ct t).rank.trans (D.pointCount v w).symm)
  simp only [eq] at out
  simp only [D.value_eq v]
  exact out


theorem cache (n : Nat) (hn : n ≤ N) (h : ∀ v, D.Ready A v) :
    Build A (n * vertexCost N t D.values.length) (fun B => D.Cache B n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Build.pure (by intro u hu; omega)
  | succ n ih =>
    rw [Nat.succ_mul]
    refine (ih (by omega)).bind fun B e saved => ?_
    refine (D.vertex ((h ⟨n,hn⟩).mono e) saved).map fun C g last i hi => ?_
    by_cases eq : i = n
    · subst i
      exact last
    · exact (saved i (by omega)).mono g

theorem product (n : Nat) (hn : n ≤ N) (h : D.Cache A N) :
    Build A (n * (8 * (t+1)^2 * 2^t)) (fun B => Stored D.ct t B
      (fun w => activeProd (D.value w) (fun _ => true) n)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact Build.pure (Stored.constant A 1)
  | succ n ih =>
    rw [Nat.succ_mul]
    refine (ih (by omega)).bind fun B e saved => ?_
    exact ((h n hn).mono e).mul saved

open Convolution

theorem read_top (ct : ∀ x : F, x+x=0) (t : Nat) (z : (tower ct t).carrier) :
    coeff ct t z (layout t) = (tower ct t).model.top z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := z
    rw [layout_succ, coeff_high ct t u]
    exact ih _

theorem search (h : ∀ v, D.Ready A v) :
    Build A (N * vertexCost N t D.values.length + N * (8 * (t+1)^2 * 2^t))
      (fun B => B.Has D.output) := by
  refine (D.cache N (Nat.le_refl _) h).bind fun B _ ready => ?_
  refine (D.product N (Nat.le_refl _) ready).map fun C _ result => ?_
  have r := result (layout t) (mem_masks.mpr (List.Sublist.refl _))
  simp only [read_top] at r
  exact r

end Family
end DualColoring.RAM
