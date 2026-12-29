import HeapBounds.SixPrices

/-!
# The exact return and charge of a surviving upper T insertion

The first fresh key x is above the two old maxima. The descent costs
five comparisons and orders the winning triple. On the second insertion
the successive tests are against its larger leaf, its root, t and x.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.OrdinaryFifteen (down7 put7)
open HeapBounds.Truncation.Concrete
open Encoding
open scoped Classical
noncomputable section

structure Gives (v : Val) (q : Cmd Heap) (n : ℕ) (o : thirtyOne.S) : Prop where
  cost : (q finish).cost v = n
  mark : ∀ k : thirtyOne.S → Tree,
    (q (fun a => Prog.pure (k (read31 a)))).run v = k o

namespace Gives
variable {v : Val} {q : Cmd Heap} {n i j : ℕ} {o : thirtyOne.S}

theorem pure (a : Heap) (e : read31 a = o) : Gives v (fun k => k a) 0 o :=
  ⟨rfl,fun k => congrArg k e⟩

theorem gt (win : v i > v j) {r : Cmd Heap} (h : Gives v q n o) :
    Gives v (fun k => greater i j (q k) (r k)) (n+1) o := by
  constructor
  · rw [greater_cost,ite_eq_left win,h.cost,Nat.add_comm]
  · intro k; rw [greater_run,ite_eq_left win,h.mark]

theorem le (lose : ¬v i > v j) {r : Cmd Heap} (h : Gives v q n o) :
    Gives v (fun k => greater i j (r k) (q k)) (n+1) o := by
  constructor
  · rw [greater_cost,ite_eq_right lose,h.cost,Nat.add_comm]
  · intro k; rw [greater_run,ite_eq_right lose,h.mark]

theorem same {a : Heap} {l : Log} (r : Executes q v l a) (h : Gives v q n o) :
    read31 a = o := by
  let k := fun t : thirtyOne.S => if t = o then Tree.nil else leaf 0
  have e := h.mark k
  rw [r.out,Prog.run] at e
  by_contra ne
  simp [k,ne,leaf] at e

end Gives

namespace UpperT
open Boundary (u d sevenOf)
def crown (o : fifteen.S) : thirtyOne.S := .inl (.e false (.d (sevenOf 0) (sevenOf 2)) o)
def other (o : fifteen.S) (a : seven.S) : thirtyOne.S := fifteen.dir (seven.unknown a (sevenOf 2)) o

def tests (v : Val) (y t p : ℕ) (leaves : Word) :=
  if v y > v t then 4
  else if v y > v p then 3 else if Higher v y leaves then 2 else 1

def result (v : Val) (y t p : ℕ) (leaves : Word) (o : fifteen.S) :=
  if v y > v t then crown o
  else if v y > v p then other o (sevenOf 0)
  else if Higher v y leaves then other o (triple.unknown d u) else other o (sevenOf 2)

def aligned (x t p i j : ℕ) (b a : Heap) :=
  Heap.node x .D (.node t .D (.node p .D (.tip i) (.tip j)) b) a

theorem finish_guard {v : Val} {x y t p i j : ℕ} (a b c : Heap)
    (ha : read7 a = sevenOf 2) (hb : read3 b = u)
    (second : v i ≤ v p) (third : v p ≤ v t)
    (leaves : Word) (larger : Higher v y leaves ↔ v y > v i) :
    Gives v (guardFill y false (aligned x t p i j b a) c)
      (tests v y t p leaves) (result v y t p leaves (read15 c)) := by
  unfold tests result guardFill aligned
  simp only [ordinary,expose,atTriple,ascent,Heap.root,Heap.set,Bool.true_and,
    Bool.not_false,ite_false,ite_true,Bool.false_eq_true,larger]
  by_cases top : v y > v t
  · have vp := lt_of_le_of_lt third top
    have vi := lt_of_le_of_lt second vp
    rw [ite_eq_left top,ite_eq_left top]
    apply Gives.gt vi
    apply Gives.gt vp
    apply Gives.gt top
    by_cases yx : v y > v x
    · apply Gives.gt yx
      apply Gives.pure
      change (Sum.inl (.e false (.d (triple.dir d (read3 b)) (read7 a)) (read15 c)) : thirtyOne.S) = _
      rw [ha,hb]
      rfl
    · apply Gives.le yx
      apply Gives.pure
      change (Sum.inl (.e false (.d (triple.dir d (read3 b)) (read7 a)) (read15 c)) : thirtyOne.S) = _
      rw [ha,hb]
      rfl
  rw [ite_eq_right top,ite_eq_right top]
  by_cases vp : v y > v p
  · have vi := lt_of_le_of_lt second vp
    rw [ite_eq_left vp,ite_eq_left vp]
    apply Gives.gt vi
    apply Gives.gt vp
    apply Gives.le top
    apply Gives.pure
    change fifteen.dir (seven.unknown (triple.dir d (read3 b)) (read7 a)) (read15 c) = _
    rw [ha,hb]
    rfl
  rw [ite_eq_right vp,ite_eq_right vp]
  by_cases vi : v y > v i
  · rw [ite_eq_left vi,ite_eq_left vi]
    apply Gives.gt vi
    apply Gives.le vp
    apply Gives.pure
    change fifteen.dir (seven.unknown (triple.unknown d (read3 b)) (read7 a)) (read15 c) = _
    rw [ha,hb]
    rfl
  · rw [ite_eq_right vi,ite_eq_right vi]
    apply Gives.le vi
    apply Gives.pure
    change fifteen.dir (seven.unknown (triple.unknown u (read3 b)) (read7 a)) (read15 c) = _
    rw [ha,hb]
    rfl

theorem two (a : Block) (k : kind a = 2) :
    a.known = false ∧ a.first.known = false ∧ a.other.known = false := by
  unfold kind at k
  cases m : a.known <;> cases n : a.first.known <;> cases r : a.other.known <;>
    simp [m,n,r] at k ⊢

theorem read_two (a : Block) (k : kind a = 2) : read7 (.seven a) = sevenOf 2 := by
  obtain ⟨i,j,l⟩ := two a k
  rw [Heap.seven,Heap.triple,Heap.triple,i,j,l]
  rfl

def pass (z : Staged) (w : Block) (k : Heap → Prog) :=
  regular z.x z.held.win.root z.held.alt.root (attach z k) w

def placed (z : Staged) (a b : Triple) (i j : ℕ) : Cmd Heap :=
  fun k => put7 z.x i j a b (fun w => pass z w k)

def price (z : Staged) (a : Triple) (v : Val) :=
  tests v z.y z.held.win.root a.root [a.first,a.other]

def state (z : Staged) (a : Triple) (v : Val) :=
  result v z.y z.held.win.root a.root [a.first,a.other] (read15 (.ready z.ready))

def put (z : Staged) (a b : Triple) : Cmd Heap :=
  fun k => down7 z.x a b (fun w => pass z w k)

def plan (z : Staged) : Cmd Heap := fun k => z.insert fun w => pass z w k

variable {v : Val} {z : Staged} {a b : Triple}

theorem ordered {i j : ℕ} (ha : kind z.held.alt = 2) (hb : b.known = false)
    (first : v i ≤ v a.root) (under : v a.root ≤ v z.held.win.root)
    (above : v z.x > v z.held.win.root)
    (larger : Higher v z.y [a.first,a.other] ↔ v z.y > v i) :
    Gives v (placed z a b i j) (price z a v + 3) (state z a v) := by
  have r := lt_of_le_of_lt under above
  have y := lt_of_le_of_lt first r
  have cb : read3 (.triple b) = u := by rw [Heap.triple,hb]; rfl
  unfold placed put7
  dsimp only
  apply Gives.gt y
  apply Gives.gt r
  unfold pass regular
  dsimp only
  apply Gives.gt above
  exact finish_guard (.seven z.held.alt) (.triple b) (.ready z.ready)
    (read_two _ ha) cb first under _ larger

theorem winner (ha : kind z.held.alt = 2) (hb : b.known = false) (hu : a.known = false)
    (pa : v a.first ≤ v a.root) (pb : v a.other ≤ v a.root)
    (under : v a.root ≤ v z.held.win.root)
    (above : v z.x > v z.held.win.root) :
    Gives v (put z a b) (price z a v + 4) (state z a v) := by
  unfold put down7
  simp only [hu,Bool.false_eq_true,ite_false]
  by_cases w : v a.first > v a.other
  · apply Gives.gt w
    apply ordered ha hb pa under above
    simp [Higher]
    omega
  · apply Gives.le w
    apply ordered ha hb pb under above
    simp [Higher]
    omega

theorem selected {h : Log} (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    (before : BEdges h z.held.win) (ok : ∀ e ∈ h, Shuffle.Answers v e)
    (above : v z.x > v z.held.win.root) :
    let a := Six.selected z.held.win.first z.held.win.other v
    Gives v (plan z) (price z a v + 5) (state z a v) := by
  obtain ⟨_,i,j⟩ := two _ hw
  unfold plan Staged.insert Six.selected
  dsimp only
  by_cases w : v z.held.win.first.root > v z.held.win.other.root
  · rw [ite_eq_left w]
    apply Gives.gt w
    exact winner ha j i (Adaptive.Above.le before.l.l ok) (Adaptive.Above.le before.l.r ok)
      (Adaptive.Above.le before.fl ok) above
  · rw [ite_eq_right w]
    apply Gives.le w
    exact winner ha i j (Adaptive.Above.le before.r.l ok) (Adaptive.Above.le before.r.r ok)
      (Adaptive.Above.le before.fr ok) above

def upper (o : fifteen.S) (f : thirtyOne.S → ℝ) := 9 + f (crown o)
def peak (o : fifteen.S) (f : thirtyOne.S → ℝ) := 8 + f (other o (sevenOf 0))
def center (o : fifteen.S) (f : thirtyOne.S → ℝ) := 7 + f (other o (triple.unknown d u))
def base (o : fifteen.S) (f : thirtyOne.S → ℝ) := 6 + f (other o (sevenOf 2))

def evaluate (z : Staged) (f : thirtyOne.S → ℝ) (σ : Ranks 31) :=
  let o := read15 (.ready z.ready)
  if value σ z.y > value σ z.held.win.root then upper o f
  else Six.reward z.held.win z.y (peak o f) (center o f) (base o f) σ

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {σ : Ranks 31} {h : Log} (e : Executes i.make (value σ) h z) (U : Prepared z h)

theorem physical_rate (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    {τ : Ranks 31} (ht : τ ∈ guardT (U.frame (reach e U stop))) (f : thirtyOne.S → ℝ) :
    rate (tPlan z) (marked lab f) τ = evaluate z f τ := by
  obtain ⟨on,above⟩ := Finset.mem_filter.mp ht
  obtain ⟨path,win⟩ := (onT_mem _ _).mp on
  obtain ⟨_,run,_⟩ := same_marked lab e U path
  have fill := selected ha hw (U.held_part.first.sub (fun _ he =>
    (List.mem_filter.mp he).1)) (follows (replay_build lab e path)) above
  let a := Six.selected z.held.win.first z.held.win.other (value τ)
  have test : Gives (value τ) (ordinaryOrder z) (price z a (value τ) + 5 + 1)
      (state z a (value τ)) := Gives.le win fill
  have c : (tPlan z).cost (value τ) = price z a (value τ) + 5 := fill.cost
  rw [rate,marked,c,Gives.same run test]
  unfold evaluate Six.reward Six.payoff price state tests result
  dsimp only [a]
  split_ifs <;> norm_num [upper,peak,center,base]

end UpperT
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.UpperT.physical_rate
