import HeapBounds.HeldProgram

/-!
# The two held insertions on original labels

These commands retain marks at each internal node and pass them to an
arbitrary subsequent program. Only the cases reachable at heights up
to four are required. Deferred nodes are created by the last insertion,
so no deferred node is visited by this procedure.

In a directed node the first child is the recorded winner. In a deferred
node the first child is the one carrying the free key. In a guarded node
the open side is always first. For E1 the other child wins on a low fill.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.OrdinaryFifteen HeapBounds.EarlyProgram HeapBounds.MarkedBuild
noncomputable section

inductive Mark where
  | U | D | Q | E0 | E1
  deriving DecidableEq

/-- The two child fields of a node also record the direction. -/
inductive Heap where
  | tip (root : ℕ)
  | node (root : ℕ) (mark : Mark) (a b : Heap)

namespace Heap

def root : Heap → ℕ
  | .tip i | .node i _ _ _ => i

def set (x : ℕ) : Heap → Heap
  | .tip _ => .tip x
  | .node _ m a b => .node x m a b

def tree : Heap → Tree
  | .tip i => leaf i
  | .node i _ a b => .node i a.tree b.tree

def triple (t : Triple) : Heap :=
  .node t.root (if t.known then .D else .U) (.tip t.first) (.tip t.other)

def seven (t : Block) : Heap :=
  .node t.root (if t.known then .D else .U) (triple t.first) (triple t.other)

def ready (r : Ready) : Heap :=
  .node r.root (if r.known then .D else .U) (seven r.first) (seven r.other)

theorem tree_ready (r : Ready) : (ready r).tree = r.tree := rfl

end Heap

inductive Return where
  | high | low | issue
  deriving DecidableEq

abbrev Sink := Return → Heap → Prog

def expose (m : Mark) (a b : Heap) (k : Heap → Heap → Prog) :=
  if m = .D then k a b else greater a.root b.root (k a b) (k b a)

/-- The candidate reached the old root. A vacant root takes the key
without a comparison. A high return restores the old root. -/
def ascent (x r : ℕ) (vacant : Bool) (m : Mark) (a b : Heap) (k : Sink) :=
  if vacant then k .high (.node x m a b)
  else greater x r (k .high (.node r m a b)) (k .low (.node x m a b))

/-- A deferred leaf test leaves the untouched leaf at the open position. -/
def atTriple (x r : ℕ) (m : Mark) (a b : Heap) (delay vacant : Bool) (k : Sink) :=
  if delay && !vacant && decide (m = .U) then
    greater x a.root
      (greater x r (k .high (.node r .U a b))
        (k .issue (.node b.root .D (.tip x) a)))
      (k .issue (.node b.root .D a (.tip x)))
  else expose m a b fun w u =>
    greater x w.root (ascent x r vacant .D w u k)
      (k .low (.node w.root .U (.tip x) u))

/-- One ordinary visit. For a lower call returning low or issue the
old winner is promoted and its direction above the sibling is lost. -/
def ordinary (x : ℕ) (delay : Bool) :
    ℕ → Bool → Heap → Sink → Prog
  | 0, _, t, k => k .low t
  | _, _, .tip i, k => k .low (.tip i)
  | 1, vacant, .node r m a b, k => atTriple x r m a b delay vacant k
  | d+2, vacant, .node r m a b, k =>
    expose m a b fun w u =>
    ordinary x delay (d+1) false w fun result z =>
      match result with
      | .high => ascent x r vacant .D z u k
      | .low => k .low (.node w.root .U z u)
      | .issue => k .low (.node w.root .Q z u)

/-- The guard occupies the open child's root during the vacant fill.
When the new key beats both old maxima, testing the guard decides which
label becomes the new root and which remains as guard. -/
def guardFill (y : ℕ) (caseB : Bool) (side other : Heap) (k : Heap → Prog) :=
  let guard := side.root
  ordinary y true 3 true side fun result z =>
    if result = .high then
      let keep := k (.node y (if caseB then .E1 else .E0) (z.set guard) other)
      let put := k (.node guard (if caseB then .E1 else .E0) z other)
      let test := greater y guard keep put
      if caseB then greater other.root y (k (.node guard .D other z)) test else test
    else if caseB then k (.node guard .D other z) else k (.node guard .D z other)

/-- The final vacant fill of an ordinary directed skeleton always
descends through the winning side. -/
def directed (y : ℕ) (side other : Heap) (k : Heap → Prog) :=
  ordinary y true 3 false side fun result z =>
    match result with
    | .high => k (.node y .D z other)
    | .low => k (.node side.root .U z other)
    | .issue => k (.node side.root .Q z other)

/-- Choose which fourteen receives x. The winning seven of that pair
has already been exposed. -/
def partnerInsert (x y : ℕ) (delay : Bool) (left : Heap) (w b : Block)
    (k : Heap → Prog) :=
  ordinary x delay 2 false (.seven w) fun step z =>
    match step with
    | .high =>
      let openSide := Heap.node x .D z (.seven b)
      greater x left.root (guardFill y true openSide left k) (directed y left openSide k)
    | .low => directed y left (.node w.root .U z (.seven b)) k
    | .issue => directed y left (.node w.root .Q z (.seven b)) k

def exposeReady (r : Ready) (k : Block → Block → Prog) :=
  if r.known then k r.first r.other
  else greater r.first.root r.other.root (k r.first r.other) (k r.other r.first)

/-- Code 18 skips the partner direction. Otherwise the selection and
delay setting are functions of the winning seven's type. -/
def partner (z : Staged) (k : Heap → Prog) :=
  let p := z.ready
  let a := z.held.win
  let b := z.held.alt
  if p.code = 18 then
    partnerInsert z.x z.y true (.ready p) a b k
  else exposeReady p fun w u =>
    if kind w = 2 then
      partnerInsert z.x z.y true (.node p.root .D (.seven w) (.seven u)) a b k
    else
      partnerInsert z.x z.y (decide (kind w = 3))
        (.node p.root .D (.seven a) (.seven b)) w u k

/-- Resume at the common continuation immediately after the early tests.
A guard restores t to the winning seven's root. -/
def attach (z : Staged) (k : Heap → Prog) : Next where
  partner := partner z k
  low := fun a =>
    directed z.y (.node z.held.win.root .U (.seven a) (.seven z.held.alt))
      (.ready z.ready) k
  ready := fun a lead =>
    let b := Heap.seven z.held.alt
    let t := z.held.win.root
    let side := if lead then Heap.node t .D (.seven a) b else Heap.node t .D b (.seven a)
    directed z.y side (.ready z.ready) k
  guard := fun a =>
    let side := Heap.node z.x .D ((Heap.seven a).set z.held.win.root) (.seven z.held.alt)
    guardFill z.y false side (.ready z.ready) k

def ordinaryOrder (z : Staged) : Cmd Heap := fun k => z.ordinary (attach z k)

def earlyOrder (z : Staged) : Cmd Heap := fun k => z.changed (attach z k)

def finish (h : Heap) := Prog.pure h.tree

/-- Full comparison program, with a continuation that may use all marks. -/
def program (i : Inventory31) (k : Heap → Prog) :=
  i.make (fun z => earlyOrder z k)

theorem conditional_gain (i : Inventory31) (lab : i.labels.Perm (List.range 31))
    (σ : Ranks 31) (k : Heap → Prog) :
    ∃ z h, Executes i.make (value σ) h z ∧ Prepared z h ∧
      Seen 31 (program i k) h ∧
      (∀ τ ∈ paths 31 (program i k) h,
        (ordinaryOrder z k).run (value τ) = (earlyOrder z k).run (value τ)) ∧
      (∑ τ ∈ paths 31 (program i k) h, (((ordinaryOrder z k).cost (value τ) : ℝ) -
        (earlyOrder z k).cost (value τ))) / (paths 31 (program i k) h).card = 1/58 := by
  obtain ⟨z,h,e,u,_,s,t,g⟩ := stage_gain i lab σ (fun z => attach z k)
  exact ⟨z,h,e,u,s,t,g⟩

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.conditional_gain
