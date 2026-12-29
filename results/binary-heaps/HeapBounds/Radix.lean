/-!
# Integer routing by output prefixes

The two numbers at a node are the weights of the inactive and active
directions. An inactive state stays on the same word. An active state
passes its weights to the children. The arguments x and y of move
carry precisely the contributions arriving from the parent.
-/
namespace HeapBounds.Truncation.Routing.Fast

inductive Tree where
  | nil
  | node (a b : Nat) (l r : Tree)
open Tree

def leaf (a b : Nat) := cond (Nat.beq (a+b) 0) nil (node a b nil nil)

def hold (m : Nat) (hi : Bool) (a : Nat) := cond hi a (a / (2*m+1))
def draw (m : Nat) (hi : Bool) (a : Nat) := cond hi 0 (a*m / (2*m+1))

def move (m : Nat) (hi : Bool) (x y : Nat) : Tree → Tree
  | nil => leaf x y
  | node a b l r =>
    let u := draw m hi a
    let v := draw m hi b
    node (x + (hold m hi a + u)) (y + u) (move m hi v v l) (move m hi 0 (hold m hi b) r)

def walk (m : Nat) : List Bool → Tree → Tree
  | [], t => t
  | a :: w, t => walk m w (move m a 0 0 t)

def trim (a : Nat) : Tree → Tree → Tree
  | nil, nil => leaf a 0
  | l, r => node a 0 l r

def keepN (x : Nat) := cond (Nat.ble (2^112 / 10^16) x) x 0

def collect (len : Nat) : Tree → Tree
  | nil => nil
  | node a b l r =>
    let z := keepN a + keepN b
    match len with
    | 0 => leaf z 0
    | n+1 => trim z (collect n l) (collect n r)

def process (m len : Nat) (w : List Bool) (x : Nat) : Tree :=
  cond (Nat.beq x 0) nil (collect len (walk m (false :: w) (node (x/2) (x/2) nil nil)))

def plus : Tree → Tree → Tree
  | nil, u => u
  | node a b l r, nil => node a b l r
  | node a b l r, node c d p q => node (a+c) (b+d) (plus l p) (plus r q)

def layer (m len : Nat) (w : List Bool) : Tree → Tree
  | nil => nil
  | node a b l r => plus (process m len w (a+b))
      (plus (layer m len (w ++ [false]) l) (layer m len (w ++ [true]) r))

def eqTree : Tree → Tree → Bool
  | nil, nil => true
  | node a b l r, node c d p q => Nat.beq a c && Nat.beq b d && eqTree l p && eqTree r q
  | _, _ => false


theorem eqTree_sound (t u : Tree) (h : eqTree t u = true) : t = u := by
  induction t generalizing u with
  | nil => cases u <;> simp_all [eqTree]
  | node a b l r il ir =>
    cases u with
    | nil => simp [eqTree] at h
    | node c d p q =>
      simp only [eqTree,Bool.and_eq_true,Nat.beq_eq] at h
      rw [il _ h.1.2,ir _ h.2,h.1.1.1,h.1.1.2]

theorem branches (m : Nat) (w : List Bool) (a : Nat) (l r lt rt u : Tree)
    (hl : layer m 9 (w ++ [false]) l = lt) (hr : layer m 9 (w ++ [true]) r = rt)
    (hu : eqTree (plus (process m 9 w (a+0)) (plus lt rt)) u = true) :
    layer m 9 w (node a 0 l r) = u := by
  rw [layer,hl,hr]
  exact eqTree_sound _ _ hu

end HeapBounds.Truncation.Routing.Fast
