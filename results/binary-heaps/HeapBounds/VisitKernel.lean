import HeapBounds.Visit

/-!
# Word prices from nonnegative visit kernels

The cost of a transition and its output distribution are stored
separately. All mixtures are convex. In particular the open kernel
is evaluated directly by removing the highest slot. This lets the
charged cost and completion obey separate bounds for arbitrary words.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section

structure Prob where
  val : ℝ
  ok : val ∈ Set.Icc (0 : ℝ) 1

namespace Prob

def reciprocal (n : ℕ) : Prob :=
  ⟨1/n,by
    by_cases z : n = 0
    · simp [z]
    have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact ⟨by positivity,(div_le_one (by linarith : (0:ℝ) < n)).mpr h⟩⟩

def half := reciprocal 2

def ratio (n m : ℕ) (h : n ≤ m) : Prob :=
  ⟨(n:ℝ)/m,by
    by_cases z : m = 0
    · simp [z]
    exact ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < m)).mpr
      (by exact_mod_cast h)⟩⟩

def combine (p : Prob) (x y : ℝ) := p.val*x + (1-p.val)*y

theorem combine_bounds {a b x y : ℝ} (p : Prob) (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) : p.combine x y ∈ Set.Icc a b := by
  have lo := p.ok.1
  have hi := sub_nonneg.mpr p.ok.2
  constructor
  · exact (show a = p.val*a + (1-p.val)*a by ring).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hx.1 lo)
        (mul_le_mul_of_nonneg_left hy.1 hi))
  · exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 lo)
        (mul_le_mul_of_nonneg_left hy.2 hi)).trans_eq (by ring)
end Prob

/-- The action of a probability distribution on prices. -/
structure Dist (S : Type) where
  eval : (S → ℝ) → ℝ
  bounds : ∀ {a b} {f : S → ℝ}, (∀ s, f s ∈ Set.Icc a b) → eval f ∈ Set.Icc a b
  mul : ∀ c f, eval (fun s => c * f s) = c * eval f
  sub : ∀ f g, eval (fun s => f s - g s) = eval f - eval g

namespace Dist
variable {S T : Type}

theorem const (d : Dist S) (x : ℝ) : d.eval (fun _ => x) = x := by
  have h := d.bounds (f := fun _ => x) (a := x) (b := x) (fun _ => ⟨le_rfl,le_rfl⟩)
  exact h.2.antisymm h.1

theorem add (d : Dist S) (f g : S → ℝ) :
    d.eval (fun s => f s + g s) = d.eval f + d.eval g := by
  rw [← sub_eq_iff_eq_add,← d.sub]
  simp

def point (s : S) : Dist S where
  eval f := f s
  bounds h := h s
  mul _ _ := rfl
  sub _ _ := rfl

def map (d : Dist S) (g : S → T) : Dist T where
  eval f := d.eval (fun s => f (g s))
  bounds h := d.bounds (fun s => h (g s))
  mul _ _ := d.mul _ _
  sub _ _ := d.sub _ _

def bind (d : Dist S) (g : S → Dist T) : Dist T where
  eval f := d.eval (fun s => (g s).eval f)
  bounds h := d.bounds (fun s => (g s).bounds h)
  mul _ _ := by simp only [Dist.mul]
  sub f k := by simp only [Dist.sub]

def mix (p : Prob) (x y : Dist S) : Dist S where
  eval f := p.combine (x.eval f) (y.eval f)
  bounds h := p.combine_bounds (x.bounds h) (y.bounds h)
  mul _ _ := by rw [x.mul,y.mul]; unfold Prob.combine; ring
  sub f k := by rw [x.sub,y.sub]; unfold Prob.combine; ring

end Dist

/-- Mean charge and output law, with the comparison budget carried
by the type. -/
structure Step (S : Type) (v : ℕ) where
  fee : ℝ
  cap : fee ∈ Set.Icc (0:ℝ) v
  out : Dist S

namespace Step
variable {S T : Type} {u v w : ℕ}

def pure (s : S) : Step S 0 := ⟨0,by simp,Dist.point s⟩

def map (x : Step S v) (g : S → T) : Step T v := ⟨x.fee,x.cap,x.out.map g⟩

def lift (x : Step S v) (h : v ≤ w) : Step S w :=
  ⟨x.fee,⟨x.cap.1,x.cap.2.trans (by exact_mod_cast h)⟩,x.out⟩

def pay (x : Step S v) (r : ℝ) (h : r ∈ Set.Icc (0:ℝ) u) : Step S (v+u) :=
  ⟨x.fee + r,⟨add_nonneg x.cap.1 h.1,by
    rw [Nat.cast_add]
    exact add_le_add x.cap.2 h.2⟩,x.out⟩

def tests (x : Step S v) (n : ℕ) : Step S (v+n) :=
  x.pay (u := n) n ⟨by positivity, le_rfl⟩

def mix (p : Prob) (x y : Step S v) : Step S v :=
  ⟨p.combine x.fee y.fee,p.combine_bounds x.cap y.cap,Dist.mix p x.out y.out⟩

def bind (x : Step S v) (g : S → Step T u) : Step T (v+u) :=
  ⟨x.fee + x.out.eval (fun s => (g s).fee),by
    have h := x.out.bounds (f := fun s => (g s).fee) (fun s => (g s).cap)
    exact ⟨add_nonneg x.cap.1 h.1,by
      rw [Nat.cast_add]
      exact add_le_add x.cap.2 h.2⟩, x.out.bind (fun s => (g s).out)⟩

def sample (d : Dist S) (g : S → Step T u) : Step T u :=
  ⟨d.eval (fun s => (g s).fee),d.bounds (fun s => (g s).cap),d.bind (fun s => (g s).out)⟩

def price (x : Step S v) (f : S → ℝ) := x.fee + x.out.eval f

theorem mix_price (p : Prob) (x y : Step S v) (f : S → ℝ) :
    (mix p x y).price f = p.combine (x.price f) (y.price f) := by
  unfold price mix Dist.mix Prob.combine
  dsimp only
  ring

theorem bind_price (x : Step S v) (g : S → Step T u) (f : T → ℝ) :
    (x.bind g).price f = x.price (fun s => (g s).price f) := by
  simp only [price,bind,Dist.bind,Dist.add,add_assoc]

end Step

/-- The two boundary prices at a normal visit. A true bit denotes
a high input. A false bit denotes a low input. -/
structure Machine (S : Type) (v c : ℕ) where
  run : Bool → S → Step S v
  finish : S → ℝ
  cost : ∀ s, finish s ∈ Set.Icc (0:ℝ) c

namespace Machine
variable {S : Type} {v c : ℕ} (M : Machine S v c)

def charge : Routing.Word → S → ℝ
  | [], _ => 0
  | a::w, s => (M.run a s).price (charge w)

def close : Routing.Word → S → ℝ
  | [], s => M.finish s
  | a::w, s => (M.run a s).out.eval (close w)

theorem extra (w : Routing.Word) (a : Bool) (s : S) :
    M.charge (w ++ [a]) s - M.charge w s ∈ Set.Icc (0:ℝ) v := by
  induction w generalizing s with
  | nil => simpa [charge,Step.price,Dist.const] using (M.run a s).cap
  | cons b w ih =>
    simp only [List.cons_append,charge,Step.price,add_sub_add_left_eq_sub,← Dist.sub]
    exact (M.run b s).out.bounds ih

theorem complete (w : Routing.Word) (s : S) :
    M.close w s ∈ Set.Icc (0:ℝ) c := by
  induction w generalizing s with
  | nil => exact M.cost s
  | cons b w ih => exact (M.run b s).out.bounds ih

def ledger {k i : ℕ} {F : ℝ} (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ F)
    (init : Step S v) (hi : init.fee ≤ (1-(i:ℝ)) * visitBound k) :
    Visits k i F where
  charged w := init.price (M.charge w)
  finish w := init.out.eval (M.close w)
  start := by simpa only [Step.price,charge,Dist.const,add_zero] using
    (show init.fee ∈ Set.Icc 0 ((1-(i:ℝ)) * visitBound k) from ⟨init.cap.1,hi⟩)
  more w a := by
    simp only [Step.price,add_sub_add_left_eq_sub,← Dist.sub]
    have h := init.out.bounds (M.extra w a)
    exact ⟨h.1,h.2.trans (by exact_mod_cast hv)⟩
  closure w := by
    have h := init.out.bounds (M.complete w)
    exact ⟨h.1,h.2.trans hc⟩

def fromLaw {k : ℕ} {F : ℝ} (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ F)
    (d : Dist S) : Visits k 1 F :=
  M.ledger hv hc ⟨0,by simp,d⟩ (by simp)

def formed {k : ℕ} {F : ℝ} (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ F)
    (init : Step S v) : Visits k 0 F :=
  M.ledger hv hc init (by simpa using init.cap.2.trans (Nat.cast_le.mpr hv))

end Machine
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Machine.extra
#print axioms HeapBounds.Truncation.Concrete.Machine.ledger

