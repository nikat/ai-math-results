import HeapBounds.RollOrbit

/-!
# Repeated low calls on the two guarded branches

The guard contributes one row of its own. Its surviving part keeps the
old mean. Its other part uses the same ordinary table as an unguarded
draw, with an adjusted input distribution on one child.
-/
namespace HeapBounds.Truncation.Concrete.Count.Roll
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}
variable (hp : p ≤ v+1) (f : a.Next → ℝ)

def gate {a : Level n v c p} (hp : p ≤ v+1) (f : a.Next → ℝ)
    (i : ℕ) (b : Bool) (x : a.Known) (y : a.S) :=
  sweep hp f (i+1) (.inl (.e b x y))

def stay (n : ℕ) (u v : ℝ) :=
  (Prob.reciprocal (2*n+1)).combine u ((Prob.reciprocal (2*n)).combine u v)

def release (a : Level n v c p) (b : Bool) (x : a.Known) :=
  if b then (a.knownL true x).out else (a.K true x).out

def orient {S : Type} (b : Bool) (f : S → S → ℝ) (x y : S) :=
  if b then f y x else f x y

theorem base_gate (b : Bool) (x : a.Known) (y : a.S) :
    gate hp f 0 b x y = stay n
      ((a.J true x).out.eval fun z => f (.inl (.e b z y)))
      ((release a b x).eval (fun z => orient b (fun s t => f (a.dir s t)) z y)) := by
  cases b <;> rfl

theorem gate_step (h : Erase.Law a) (i : ℕ) (b : Bool) (x : a.Known) (y : a.S) :
    gate hp f (i+1) b x y =
      stay n (gate hp f i b x y) ((release a b x).eval
        (fun z => orient b (direct hp f i) z y)) := by
  let w : a.Next → ℝ := sweep hp f (i+1)
  have e : (a.J true x).out.eval (fun z => w (.inl (.e b z y))) = gate hp f i b x y :=
    output_neutral (Erase.liftLaw h hp) true (.inl (.e b x y)) (sweep hp f i)
  calc
    _ = gate hp w 0 b x y := rfl
    _ = _ := by rw [base_gate,e]; rfl

theorem integrate_stay {S : Type} (d : Dist S) (g k : S → ℝ) :
    d.eval (fun z => stay n (g z) (k z)) = stay n (d.eval g) (d.eval k) := by
  simp only [stay,Prob.combine,Dist.add,Dist.mul]

def release_exact (r : Ready a) (b : Bool) (x : a.Known) : Exact (release a b x) := by
  cases b
  · exact r.K true x
  · exact r.vacant true x

theorem release_mean (r : Ready a) (b : Bool) (d : Dist a.Known) (e : Dist a.S)
    (w : a.S → a.S → ℝ) :
    (d.eval fun x => e.eval fun y =>
      (release a b x).eval (fun z => orient b w z y)) =
    pairs (d.bind (release a b)) e (orient b w) := by
  apply congrArg d.eval
  funext x
  exact ((release_exact r b x).exchange e (orient b w)).symm

theorem gate_mean (h : Erase.Law a) (r : Ready a) (i : ℕ) (b : Bool)
    (d : Dist a.Known) (e : Dist a.S) :
    pairs d e (gate hp f (i+1) b) = stay n (pairs d e (gate hp f i b))
      (pairs (d.bind (release a b)) e (orient b (direct hp f i))) := by
  rw [← release_mean r b d e]
  have step (x : a.Known) : e.eval (gate hp f (i+1) b x) =
      stay n (e.eval (gate hp f i b x))
        (e.eval fun y => (release a b x).eval (fun z => orient b (direct hp f i) z y)) := by
    rw [funext (gate_step hp f h i b x),integrate_stay]
  unfold pairs
  rw [funext step,integrate_stay]

end
end HeapBounds.Truncation.Concrete.Count.Roll
