import HeapBounds.ReflectGrid

/-! Descent through one further parent. Equal branches, a vacant group
filtered by the first comparison, and an unchanged group have the same
integer normalization. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Guard Guard.Letter Guard.Mark

def adjust (m : ℕ) : ℕ → I → I
  | _, .nil => .nil
  | k, .node x l r =>
    .node (x * den m ^ k) (adjust m (k-1) l) (adjust m (k-1) r)

def depth : ℕ → I → Bool
  | _, .nil => true
  | 0, .node _ .nil .nil => true
  | 0, _ => false
  | k+1, .node _ l r => depth k l && depth k r

inductive Rule | fair | vacant | plain

def unit (m : ℕ) : ℤ := 2*((m:ℤ)-1)

def distribute (m : ℕ) (r : Rule) (x : I) : I :=
  match r with
  | .fair => I.mul ((m:ℤ)-1) (I.add x (I.before L x))
  | .vacant => I.add (I.mul ((m:ℤ)-1) x)
       (I.add (I.mul m (I.before L x)) (I.mul (-1) (I.before H x)))
  | .plain => I.mul (unit m) x

def scatter (m k : ℕ) (t : Mark) (x : I) := walk m (adjust m k x) t

def collapse (m : ℕ) (r : Rule) (hi : Bool) (x : Form) :=
  distribute m r (I.add (cond hi (I.before H x.left) x.left) x.right)

def step (m k : ℕ) (t : Mark) (hi : Bool) (a b : Rule) (x : Form) : Form :=
  let l := scatter m k t x.left
  let r := scatter m k t x.right
  ⟨0,unit m * ((den m:ℤ)^k*x.root + l.root + r.root),
   collapse m a false l, collapse m b hi r⟩

def enough (k : ℕ) (x : Form) := depth k x.left && depth k x.right

def up (m k : ℕ) (s : ℤ) := unit m * ((den m:ℤ)^k*s)

def start (m : ℕ) (d : Routing.Fast.Tree) (p : Phase) : Form :=
  difference m (source m 8 d p)

def first (m : ℕ) (p : Phase) (x : Form) :=
  match p with
  | .formation => step m 10 (.D false) true .fair .plain x
  | .firstVisit => step m 10 (.D false) true .vacant .vacant x

def second (p : Phase) (x : Form) :=
  match p with
  | .formation => step 63 12 .U false .fair .vacant x
  | .firstVisit => step 63 12 .U false .vacant .vacant x

def verify (x : Form) (s : ℤ) (u v : ℕ) (a b : Basis) : Bool :=
  decide (x.root * v = s*u) && I.agrees a.den s x.left (I.edges a.data) &&
    I.agrees b.den s x.right (I.edges b.data)

def combined (x : Form) (s : ℤ) (u v : ℕ) (a : Basis) : Bool :=
  decide (x.root * v = s*u) && I.agrees a.den s (I.add x.left x.right) (I.edges a.data)

def seven (p : Phase) := first 63 p (start 127 level7 p)
def sevenScale (p : Phase) := up 63 10 (factor 127 8 p)
def mid (p : Phase) := first 127 p (start 255 level8 p)
def eight (p : Phase) := second p (mid p)
def eightScale (p : Phase) := up 63 12 (up 127 10 (factor 255 8 p))

end HeapBounds.TermCheck.PrefixData.Reflect
