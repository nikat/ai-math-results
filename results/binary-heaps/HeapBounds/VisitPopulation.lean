import HeapBounds.VisitBoundary

/-!
# Mark filters, upper pools and the eight concrete word ledgers

Scores larger than nine are immaterial to the filters. A missing
score is represented by ten, since all other scores are nonnegative.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section

namespace Level
variable {n v c p : ℕ} (a : Level n v c p)

def isU : a.Next → Bool
  | .inr (.u _ _) => true
  | _ => false

def isD : a.Next → Bool
  | .inl (.d _ _) => true
  | _ => false

def exposed : a.Next → Dist (Option a.Directed)
  | .inr (.u x y) => Dist.fair (some (.d x y)) (some (.d y x))
  | .inl t => Dist.point (some t)
  | _ => Dist.point none

def oriented (d : Dist a.Next) (fallback : a.Directed) :=
  (d.bind a.exposed).choose fallback

/-- A high win produces an ordered pair with the touched side first. -/
def rightPool (d : Dist a.S) : Dist a.Directed :=
  ((d.bind fun x => (a.high true x).out).prod d).map fun x => .d x.1 x.2

def leftPool (ne : IsEmpty a.Pending) (d : Dist a.S) : Dist a.Next :=
  ((d.bind fun x => ((a.machine ne).run false x).out).prod d).map fun x => a.unknown x.1 x.2

/-- Filter on the touched side before adjoining the untouched side.
The supplied test is precisely the negative D test at that side. -/
def continuing (ne : IsEmpty a.Pending) (d : Dist a.S) (nonD : a.S → Bool) : Dist a.Next :=
  let low := d.bind fun x => ((a.machine ne).run false x).out
  ((low.given nonD).prod d).map fun x => a.unknown x.1 x.2

end Level

namespace Boundary

def tripleScore : triple.S → ℕ
  | .inl _ => 2
  | .inr _ => 0

def score7 : triple.Next → ℕ
  | .inr (.u x y) => tripleScore x + tripleScore y
  | .inr (.q _ y) => 1 + tripleScore y
  | _ => 10

def score15 : seven.Next → ℕ
  | .inr (.u x y) => score7 x + score7 y
  | _ => 10

def score31 : fifteen.Next → ℕ
  | .inr (.u x y) => score15 x + score15 y
  | _ => 10

def score63 : thirtyOne.Next → ℕ
  | .inr (.u x y) => score31 x + score31 y
  | _ => 10

def unreserved : thirtyOne.Next → Bool
  | .inr (.u x y) => !(right31 x || right31 y)
  | _ => false

def highPrefix : thirtyOne.Next → Bool
  | .inl (.d (.inl (.d (.inl (.d (.inl (.d _ _)) _)) _)) _) => true
  | _ => false

def classX := law63.given fun t => unreserved t && decide (score63 t ≤ 8)
def classZ := law63.given fun t => unreserved t && decide (score63 t = 9)
def pool5 := law63.given fun t => unreserved t && decide (9 < score63 t)

def default63 : thirtyOne.Directed := .d (.inl default31) (.inl default31)
def default127 : layer5.Directed := .d (.inl default63) (.inl default63)
def default255 : layer6.Directed := .d (.inl default127) (.inl default127)

/-- Conditional orientation of a reserved height-five group.
The two sides remain in the same joint law. -/
def onWinner : fifteen.Next → Dist (Option fifteen.Directed)
  | .inl (.d x y) => Dist.point (if score15 x ≤ 7 then some (.d x y) else none)
  | .inr (.u x y) => Dist.fair (if score15 x ≤ 7 then some (.d x y) else none)
      (if score15 y ≤ 7 then some (.d y x) else none)
  | _ => Dist.point none

def onOrdered (x y : fifteen.Next) : Dist (Option thirtyOne.Pair) :=
  if right31 y then
    (onWinner x).map fun z => z.map (fun t => (t,asKnown thirtyOne default31 y))
  else Dist.point none

def firstDraw : thirtyOne.Next → Dist (Option thirtyOne.Pair)
  | .inr (.u x y) => Dist.mix Prob.half (onOrdered x y) (onOrdered y x)
  | _ => Dist.point none

def first5 := (law63.bind firstDraw).choose (default31,default31)

def exposureClass : thirtyOne.Directed → ℕ
  | .d (.inr (.u x y)) _ => if seven.isU x && seven.isU y then 0 else 1
  | _ => 2

def losingClass : thirtyOne.Directed → ℕ
  | .d (.inl (.d (.inl (.d (.inl (.d x _)) _)) _)) _ => if tripleScore x = 0 then 0 else 1
  | _ => 2

def accepted6 (t : layer5.Pair) : Bool :=
  let i := exposureClass t.1
  let j := losingClass t.2
  decide (i ≤ j ∧ j ≤ 1)

def high5 := (pool5.bind fun x => (layer5.high true x).out).map (asKnown layer5 default63)

def first6 := ((thirtyOne.oriented pool5 default63).prod high5).given accepted6
def guard6 := (thirtyOne.oriented classX default63).prod
  ((law63.given highPrefix).map (asKnown layer5 default63))

/-- A proportional cut in X leaves an unchanged conditional law.
The other population in the left pool is exactly Z. -/
def leftWeight : Prob :=
  ⟨(Pricing.x-Pricing.y)/Pricing.u,by
    norm_num [Pricing.u,Pricing.x,Pricing.y,Pricing.z]⟩

def left5 := Dist.mix leftWeight classX classZ
def left6 := layer5.leftPool ⟨fun z => Empty.elim z⟩ left5
def left7 := layer6.leftPool ⟨fun z => Empty.elim z⟩ left6

def pool6 := layer5.continuing ⟨fun z => Empty.elim z⟩ pool5 (fun t => !thirtyOne.isD t)
def pool7 := layer6.continuing ⟨fun z => Empty.elim z⟩ pool6 (fun t => !layer5.isD t)

def guard7 := (layer5.oriented left6 default127).prod (layer5.rightPool pool5)
def guard8 := (layer6.oriented left7 default255).prod (layer6.rightPool pool6)

def high6 := (pool6.bind fun x => (layer6.high true x).out).map (asKnown layer6 default127)
def high7 := (pool7.bind fun x => (layer7.high true x).out).map (asKnown layer7 default255)

def first7 := (layer5.oriented pool6 default127).prod high6
def first8 := (layer6.oriented pool7 default255).prod high7

def populations : Populations :=
  ⟨law63,first5,guard6,guard7,guard8,first6,first7,first8⟩

def kernels : Kernels := populations.kernels

theorem no_first_charge :
    kernels.firstFive.after.total [] = kernels.firstFive.before.total [] ∧
    kernels.firstFive.diff [] = 0 ∧ kernels.j6.diff [] = 0 ∧
    kernels.j7.diff [] = 0 ∧ kernels.j8.diff [] = 0 :=
  ⟨populations.empty,populations.vanishing⟩

def observed {k s : ℕ} (p : Switch k s) :=
  ((Routing.Sparse.sparseRun k 13).map (fun e => (e.2:ℝ)/2^112 * p.diff e.1)).sum

def projected (k : ℕ) (phase : Guard.Phase) {n v c p : ℕ} (a : Level n v c p)
    (ne : IsEmpty a.Pending) (d : Dist a.Pair) :=
  Guard.rootPrice n phase (Level.table k) +
    Guard.Law.eval (Guard.childLaw n phase (Level.table k) false) (a.selectedPrice ne d false) +
    Guard.Law.eval (Guard.childLaw n phase (Level.table k) true) (a.selectedPrice ne d true)

/-- The three formations and three first visits, all with the same
kernel family used in the numerical theorem. The right sides start
the exact signed computation before descent and clipping. -/
theorem six :
    observed kernels.g6 = projected 6 .formation layer5 ⟨fun z => Empty.elim z⟩ guard6 ∧
    observed kernels.g7 = projected 7 .formation layer6 ⟨fun z => Empty.elim z⟩ guard7 ∧
    observed kernels.g8 = projected 8 .formation layer7 ⟨fun z => Empty.elim z⟩ guard8 ∧
    observed kernels.j6 = projected 6 .firstVisit layer5 ⟨fun z => Empty.elim z⟩ first6 ∧
    observed kernels.j7 = projected 7 .firstVisit layer6 ⟨fun z => Empty.elim z⟩ first7 ∧
    observed kernels.j8 = projected 8 .firstVisit layer7 ⟨fun z => Empty.elim z⟩ first8 := by
  exact ⟨layer5.expand (k := 6) ⟨fun z => Empty.elim z⟩ (by decide) (by decide)
      (by norm_num [finishBound]) guard6 .formation,
    layer6.expand (k := 7) ⟨fun z => Empty.elim z⟩ (by decide) (by decide)
      (by norm_num [finishBound]) guard7 .formation,
    layer7.expand (k := 8) ⟨fun z => Empty.elim z⟩ (by decide) (by decide)
      (by norm_num [finishBound]) guard8 .formation,
    layer5.expand (k := 6) ⟨fun z => Empty.elim z⟩ (by decide) (by decide)
      (by norm_num [finishBound]) first6 .firstVisit,
    layer6.expand (k := 7) ⟨fun z => Empty.elim z⟩ (by decide) (by decide)
      (by norm_num [finishBound]) first7 .firstVisit,
    layer7.expand (k := 8) ⟨fun z => Empty.elim z⟩ (by decide) (by decide)
      (by norm_num [finishBound]) first8 .firstVisit⟩

end Boundary

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Boundary.kernels
#print axioms HeapBounds.Truncation.Concrete.Boundary.no_first_charge
#print axioms HeapBounds.Truncation.Concrete.Boundary.six
