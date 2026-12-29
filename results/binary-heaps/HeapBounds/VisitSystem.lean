import HeapBounds.VisitLevels
import HeapBounds.Kernels

/-!
# The eight visit ledgers

Triples supply the base cases. Deferred states are propagated to
height five where outgoing vacancies are filled immediately. The
upper layers therefore have only the marks U, D, E₀ and E₁.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section

/-- A known triple has ordered leaves. The only other triple has two
unordered leaves. Delayed descent may leave an ordered pair under a
free root, encoded by the single pending state. -/
def triple : Level 3 2 0 1 where
  Known := Unit
  Other := Unit
  Pending := Unit
  J _ _ := ((Step.pure ()).tests 1).lift (by decide)
  K _ _ := ((Step.pure (.inr ())).tests 1).lift (by decide)
  H d _ := if d then ((Step.pure (.inr ())).tests 2).lift (by decide)
    else (Step.pure (.inl ())).tests 3
  L d _ :=
    if d then (Step.pure (.inr ())).pay (u := 3) (3/2) (by norm_num)
    else Step.mix (Prob.reciprocal 3) ((Step.pure (.inl (.inl ()))).tests 3)
      (((Step.pure (.inl (.inr ()))).tests 2).lift (by decide))
  pendingH _ _ := ((Step.pure ()).tests 2).lift (by decide)
  clear _ _ := Step.mix (Prob.reciprocal 3) ((Step.pure (.inl ())).tests 1)
    ((Step.pure (.inr ())).tests 1)
  finish _ := 0
  complete _ := by simp

namespace Level
variable {n v c p : ℕ} (a : Level n v c p)

/-- Resolve an outgoing G at the boundary. The price of the second
call depends on the output of the first, through Step.bind. -/
def resolve : a.S ⊕ a.Pending → Step a.S p
  | .inl x => (Step.pure x).lift (Nat.zero_le _)
  | .inr x => a.clear true x

def sealBoundary : Level n (v+p) c 0 where
  Known := a.Known
  Other := a.Other
  Pending := Empty
  J d x := (a.J d x).lift (by omega)
  K d x := (a.K d x).lift (by omega)
  H d x := (a.H d x).lift (by omega)
  L d x := (((a.L d x).bind a.resolve).map Sum.inl).lift (by omega)
  pendingH _ := Empty.elim
  clear _ := Empty.elim
  finish := a.finish
  complete := a.complete

/-- Above the boundary no Q can occur. The pending argument in that
constructor would have to be a member of an empty type. -/
def upper (empty : IsEmpty a.Pending) : Level (2*n+1) (v+2) (c+c+p) 0 where
  Known := a.Directed
  Other := a.Plain
  Pending := Empty
  J := a.j
  K := a.k
  H := a.h
  L d t := match t with
    | .u x y =>
      ((Step.mix Prob.half (a.orderedL d x y) (a.orderedL d y x)).map Sum.inl).tests 1
    | .q x _ => (empty.false x).elim
  pendingH _ := Empty.elim
  clear _ := Empty.elim
  finish := a.finishNext
  complete := a.finish_bound

def machine (empty : IsEmpty a.Pending) : Machine a.S (v+1) c where
  run b x := if b then a.high true x
    else (a.low true x).map (Sum.elim id (fun z => (empty.false z).elim))
  finish := a.finish
  cost := a.complete

end Level

def seven : Level 7 4 1 3 := triple.next (by decide)
def fifteen : Level 15 6 5 5 := seven.next (by decide)
def thirtyOne : Level 31 8 15 7 := fifteen.next (by decide)
def unsealed : Level 63 10 37 9 := thirtyOne.next (by decide)

def layer5 : Level 63 19 37 0 := unsealed.sealBoundary
def layer6 : Level 127 21 74 0 := layer5.upper ⟨fun x => Empty.elim x⟩
def layer7 : Level 255 23 148 0 := layer6.upper ⟨fun x => Empty.elim x⟩
def layer8 : Level 511 25 296 0 := layer7.upper ⟨fun x => Empty.elim x⟩

def run5 := layer5.machine ⟨fun x => Empty.elim x⟩
def run6 := layer6.machine ⟨fun x => Empty.elim x⟩
def run7 := layer7.machine ⟨fun x => Empty.elim x⟩
def run8 := layer8.machine ⟨fun x => Empty.elim x⟩

def ordinary (d : Dist layer5.S) : Visits 5 1 51 :=
  run5.fromLaw (by decide) (by norm_num) d

/- Left and right are known after the direction exposure. The
control always proceeds on the left. The guard compares the exposed
second key of the left block with the right root. -/
namespace Level
variable {n v c p : ℕ} (a : Level n v c p)

abbrev Pair := a.Known × a.Known

def choice (alt : Bool) (x : a.Pair) : Dist a.Directed :=
  if alt then
    Dist.mix (Prob.ratio (n-1) (2*n-1) (by omega))
      (Dist.point (.e false x.1 (.inl x.2))) (Dist.point (.e true x.2 (.inl x.1)))
  else Dist.point (.d (.inl x.1) (.inl x.2))

def selected (d : Dist a.Pair) (alt : Bool) := d.bind (a.choice alt)

def initial (d : Dist a.Pair) (alt : Bool) : Dist a.Next :=
  (a.selected d alt).map Sum.inl

/-- Equality holds for arbitrary mixtures over selected pairs. -/
theorem same_finish (d : Dist a.Pair) :
    (a.initial d true).eval a.finishNext = (a.initial d false).eval a.finishNext := by
  simp only [initial,selected,choice,ite_true,Bool.false_eq_true,ite_false,
    Dist.map,Dist.bind,Dist.mix,Dist.point,finishNext,Prob.combine]
  congr 1
  funext x
  ring

def form (d : Dist a.Pair) (alt : Bool) : Step a.Next (v+2+1) :=
  (Step.sample (a.selected d alt) fun t =>
    Step.mix (Prob.reciprocal (2*n+1)) ((a.j true t).map Sum.inl) (a.k true t)).lift
    (by omega)

end Level

/-- The external inputs are probability laws of the initial 63-key
state and the oriented pairs eligible for each change. No visit
charges, completion prices, or word-length estimates are inputs. -/
structure Populations where
  base : Dist layer5.S
  first5 : Dist thirtyOne.Pair
  guard6 : Dist layer5.Pair
  guard7 : Dist layer6.Pair
  guard8 : Dist layer7.Pair
  first6 : Dist layer5.Pair
  first7 : Dist layer6.Pair
  first8 : Dist layer7.Pair

def Machine.first {S : Type} {v c k : ℕ} (M : Machine S v c)
    (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ finishBound k) (d : Bool → Dist S) :
    Switch k 1 where
  before := M.fromLaw hv hc (d false)
  after := M.fromLaw hv hc (d true)
  kind := le_rfl

def Machine.merge {S : Type} {v c k : ℕ} (M : Machine S v c)
    (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ finishBound k) (d : Bool → Step S v) :
    Switch k 0 where
  before := M.formed hv hc (d false)
  after := M.formed hv hc (d true)
  kind := Nat.zero_le _

def Populations.kernels (b : Populations) : Kernels where
  ordinary := ordinary b.base
  firstFive := run5.first (by decide) (by norm_num [finishBound]) (thirtyOne.initial b.first5)
  g6 := run6.merge (by decide) (by norm_num [finishBound]) (layer5.form b.guard6)
  g7 := run7.merge (by decide) (by norm_num [finishBound]) (layer6.form b.guard7)
  g8 := run8.merge (by decide) (by norm_num [finishBound]) (layer7.form b.guard8)
  j6 := run6.first (by decide) (by norm_num [finishBound]) (layer5.initial b.first6)
  j7 := run7.first (by decide) (by norm_num [finishBound]) (layer6.initial b.first7)
  j8 := run8.first (by decide) (by norm_num [finishBound]) (layer7.initial b.first8)

theorem Machine.empty {S : Type} {v c k : ℕ} (M : Machine S v c)
    (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ finishBound k) (d : Bool → Dist S)
    (same : (d true).eval M.finish = (d false).eval M.finish) :
    (M.first hv hc d).after.total [] = (M.first hv hc d).before.total [] := by
  simp only [Machine.first,Visits.total,fromLaw,ledger,Step.price,charge,close,Dist.const,same]

theorem Populations.empty (b : Populations) :
    b.kernels.firstFive.after.total [] = b.kernels.firstFive.before.total [] :=
  run5.empty (k := 5) (by decide) (by norm_num [finishBound]) (thirtyOne.initial b.first5)
    (thirtyOne.same_finish b.first5)

theorem Populations.vanishing (b : Populations) :
    b.kernels.firstFive.diff [] = 0 ∧ b.kernels.j6.diff [] = 0 ∧
    b.kernels.j7.diff [] = 0 ∧ b.kernels.j8.diff [] = 0 := by
  have zero {k : ℕ} {x : Switch k 1} (h : x.after.total [] = x.before.total []) :
      x.diff [] = 0 := by simp [Switch.diff,Switch.test,h]
  exact ⟨zero b.empty,
    zero (run6.empty (k := 6) (by decide) (by norm_num [finishBound])
      (layer5.initial b.first6) (layer5.same_finish b.first6)),
    zero (run7.empty (k := 7) (by decide) (by norm_num [finishBound])
      (layer6.initial b.first7) (layer6.same_finish b.first7)),
    zero (run8.empty (k := 8) (by decide) (by norm_num [finishBound])
      (layer7.initial b.first8) (layer7.same_finish b.first8))⟩

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.ordinary
#print axioms HeapBounds.Truncation.Concrete.Level.same_finish

#print axioms HeapBounds.Truncation.Concrete.Populations.kernels
#print axioms HeapBounds.Truncation.Concrete.Populations.empty
#print axioms HeapBounds.Truncation.Concrete.Populations.vanishing
