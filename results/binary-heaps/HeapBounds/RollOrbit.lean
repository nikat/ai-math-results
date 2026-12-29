import HeapBounds.RollKernel

/-!
# Repeated low transitions on independent marginals

An entry of the two tables is indexed by the numbers of previous
resolved visits to the two children. The second table uses the
opposite orientation. The transition only increments a counter or swaps
the two counters. Its table therefore has a quadratic number of indices.
-/
namespace HeapBounds.Truncation.Concrete.Count.Roll
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {S T : Type}

def orbit (k : S → Dist S) (a : Dist S) : ℕ → Dist S
  | 0 => a
  | i+1 => (orbit k a i).bind k

def finiteOrbit {k : S → Dist S} (hk : ∀ x, Exact (k x)) {a : Dist S} (ha : Exact a) :
    ∀ i, Exact (orbit k a i)
  | 0 => ha
  | i+1 => (finiteOrbit hk ha i).bind hk

theorem shift (k : S → Dist S) (a : Dist S) (f : S → ℝ) (i j : ℕ) :
    (orbit k a i).eval (walk k f j) = (orbit k a (i+j)).eval f := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    change (orbit k a (i+1)).eval (walk k f j) = _
    rw [ih,show i+1+j = i+(j+1) by omega]

theorem walk_eval (k : S → Dist S) (a : Dist S) (f : S → ℝ) (i : ℕ) :
    a.eval (walk k f i) = (orbit k a i).eval f := by
  simpa only [orbit,Nat.zero_add] using shift k a f 0 i

def pairs (d : Dist S) (e : Dist T) (w : S → T → ℝ) :=
  d.eval fun x => e.eval (w x)

def grid (k : S → Dist S) (d e : Dist S) (w : S → S → ℝ) (i j : ℕ) :=
  pairs (orbit k d i) (orbit k e j) w

abbrev Panel := ℕ → ℕ → ℝ
abbrev Board := Panel × Panel

def table (k : S → Dist S) (d e : Dist S) (w : S → S → ℝ) : Board :=
  (grid k d e w,grid k e d w)

def next (p : Prob) (x y : Panel) (i j : ℕ) :=
  p.combine (x i j) (Prob.half.combine (x (i+1) j) (y j (i+1)))

def update (p : Prob) (g : Board) : Board :=
  (next p g.1 g.2,next p g.2 g.1)

def iter (p : Prob) (g : Board) : ℕ → Board
  | 0 => g
  | m+1 => update p (iter p g m)

theorem advance_grid (p : Prob) (k : S → Dist S) (d e : Dist S)
    (ek : ∀ t, Exact (k t)) (ee : Exact e) (w : S → S → ℝ)
    (i j : ℕ) :
    grid k d e (fun x y => p.combine (w x y) ((k x).eval (fun z => sym w z y))) i j =
      next p (grid k d e w) (grid k e d w) i j := by
  let a := orbit k d i
  let b := orbit k e j
  let c := orbit k d (i+1)
  have hb := finiteOrbit ek ee j
  have E (x : S) : b.eval (fun y => (k x).eval (fun z => sym w z y)) =
      (k x).eval (fun z => b.eval (fun y => sym w z y)) :=
    hb.exchange (k x) (fun y z => sym w z y)
  have R : c.eval (fun z => b.eval fun y => w y z) =
      b.eval (fun y => c.eval (w y)) :=
    (hb.exchange c w).symm
  change a.eval (fun x => b.eval (fun y => p.combine (w x y)
    ((k x).eval (fun z => sym w z y)))) =
      p.combine (pairs a b w) (Prob.half.combine (pairs c b w) (pairs b c w))
  have G : a.eval (fun x => b.eval fun y => (k x).eval (fun z => sym w z y)) =
      c.eval (fun z => b.eval fun y => sym w z y) := by
    rw [funext E]
    rfl
  simp only [Prob.combine,Dist.add,Dist.mul,G,pairs]
  simp only [sym,Prob.combine,Dist.add,Dist.mul,R]

variable {n v c p : ℕ} {a : Level n v c p}
variable (hp : p ≤ v+1) (f : a.Next → ℝ)

def settleExact (r : Ready a) (b : Bool) : ∀ z, Exact (settle a b z)
  | .inl x => Exact.point x
  | .inr x => r.clear b x

def lowerExact (r : Ready a) (x : a.S) : Exact (low a x) :=
  (r.low true x).bind (settleExact r (Level.delayAtQ n))

theorem transfer (h : Erase.Law a) (r : Ready a) {d e : Dist a.S} (hd : Exact d)
    (he : Exact e) (m : ℕ) :
    table (low a) d e (direct hp f m) =
      iter (Prob.reciprocal (2*n+1)) (table (low a) d e (direct hp f 0)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter,← ih]
    have t := funext (fun x => funext (direct_step hp f h m x))
    rw [t]
    apply Prod.ext
    · exact funext fun i => funext fun j =>
        advance_grid _ _ _ _ (lowerExact r) he (direct hp f m) i j
    · exact funext fun i => funext fun j =>
        advance_grid _ _ _ _ (lowerExact r) hd (direct hp f m) i j

end
end HeapBounds.Truncation.Concrete.Count.Roll
