import DualColoring.UniformProduct
import DualColoring.BoundedCore

/-!
# Word-array execution of the ranked product

The pure loop identities remove cost annotations from the numeric
algorithm. Each scan over an exponential domain runs a polynomial body.
The outer rank loop stores the entire array of columns before it is read
by subsequent mask scans.
-/

namespace DualColoring.Uniform.Bounded
open Machine (Val Op Enc put)
open Square Convolution Ranked

theorem collect_map (t : Nat) (p : Nat → Work Vec) :
    (collect t p).val = ((List.range (t+1)).map fun i => (p i).val).toArray := by
  simp only [collect, walk_val]

theorem passes_fold (T : Ops) (t : Nat) (a : Vec) (d : Mask) :
    (passes T t a d).val = d.foldr (fun j x => (pass T t j x).val) a := by
  induction d with
  | nil => rfl
  | cons j d ih =>
    simp only [passes, List.foldr_cons, ih]

theorem transform_fold (T : Ops) (t : Nat) (p : Mask → Work Nat) :
    (transform T t p).val =
      (layout t).foldr (fun j x => (pass T t j x).val) (tab t p).val :=
  passes_fold T t _ _

theorem dot_fold (T : Ops) (z t r : Nat) (a b : Grid) (s : Mask) (l : List Nat) :
    (dot T z t r a b s l).val = l.foldr (fun i acc =>
      alu T false (alu T true (read (getCol a i) s) (read (getCol b (r-i)) s)) acc) z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [dot, List.foldr_cons, ih]

end DualColoring.Uniform.Bounded

namespace DualColoring.Uniform.Bounded.Real
open Square Convolution Ranked

variable {Γ : Ctx} {W : Γ.X → CodeField} {t j : Γ.X → Nat}
  {X Y : Γ.X → Vec} {A B : Γ.X → Grid}

private theorem rank_small (hk : ∀ x, t x ≤ Γ.k x) : Small Γ t :=
  (Small.n Γ).mono fun x => Nat.le_trans (hk x) (Γ.hk x)

private theorem mask_small {s : Γ.X → Mask} (ts : Small Γ t)
    (hs : ∀ x, s x ∈ masks (Square.layout (t x))) :
    Small Γ (fun x => (s x).length) :=
  ts.mono fun x => mask_le (hs x)

/-- One dense pass, with two indexed reads from the same stored input. -/
private theorem butterfly_pass (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (hj : P Γ j) (hx : P Γ X) :
    D Γ (fun x => (Ranked.pass (direct (W x)).tab (t x) (j x) (X x)).val) := by
  refine Real.tab ht hk (fun x s => tick (64*(t x+1)^2 + 16)
    (if j x ∈ s then Uniform.alu (direct (W x)).tab false
      (Uniform.read (X x) (s.erase (j x))) (Uniform.read (X x) s)
    else Uniform.read (X x) s)) ?_
  intro Δ p s hs valid
  have sz := mask_small ((rank_small hk).lift p) valid
  have low := hs.erase (hj.lift p) sz
  have small : Small Δ (fun y => ((s y).erase (j (p.get y))).length) :=
    sz.mono (fun _ => List.erase_sublist.length_le)
  have a := Real.read (hx.lift p) low small
  have b := Real.read (hx.lift p) hs sz
  have sum := Real.alu (hw.lift p) (Real.bool Δ false) a b
  refine (Real.cond ((hj.lift p).mem hs sz) sum b).eq ?_
  intro y
  simp only [tick_val, decide_eq_true_eq]

/-- The accumulator of the fold is the handle of the preceding array.
The fold length is the number of bits, independently of the mask count. -/
private theorem transformed (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) {f : Γ.X → Mask → Work Nat}
    (init : D Γ (fun x => (Uniform.tab (t x) (f x)).val)) :
    D Γ (fun x => (transform (direct (W x)).tab (t x) (f x)).val) := by
  have sz := rank_small hk
  have len : Small Γ (fun x => (Square.layout (t x)).length) :=
    sz.mono fun x => by simp [Square.layout]
  simp only [transform_fold]
  refine Real.foldr (Real.layout ht sz) len init
    (fun x i a => (Ranked.pass (direct (W x)).tab (t x) i a).val) ?_
  intro Δ p _ _ hi ha _
  exact butterfly_pass (hw.lift p) (ht.lift p)
    (fun y => by rw [p.k]; exact hk _) hi ha

/-- The outer array stores handles, one for each rank. -/
private theorem columns_array (ht : P Γ t) (ts : Small Γ t) (f : Γ.X → Nat → Work Vec)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (i : Δ.X → Nat), P Δ i →
      (∀ y, i y ≤ t (p.get y)) → D Δ (fun y => (f (p.get y) (i y)).val)) :
    D Γ (fun x => (collect (t x) (f x)).val) := by
  have ranks := Real.range (ht.add (Real.num Γ 1) ts.succ) ts.succ
  have len : Small Γ (fun x => (List.range (t x+1)).length) :=
    ts.succ.mono (fun _ => by rw [List.length_range]; exact Nat.le_refl _)
  simp only [collect_map]
  apply Real.toArray
  refine Real.map ranks len (fun x i => (f x i).val) ?_
  intro Δ p i hi mem
  exact body Δ p i hi (fun y => Nat.le_of_lt_succ (List.mem_range.mp (mem y)))

private theorem lift_one (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (hx : P Γ X) (hj : P Γ j) :
    D Γ (fun x => (liftCol (direct (W x)).tab (W x).zero (t x) (X x) (j x)).val) := by
  refine transformed hw ht hk (f := fun x s => tick (32*(t x+1)^2+4)
    (if s.length = j x then Uniform.read (X x) s else (W x).zero)) ?_
  refine Real.tab ht hk _ ?_
  intro Δ p s hs valid
  have sz := mask_small ((rank_small hk).lift p) valid
  have a := Real.read (hx.lift p) hs sz
  refine (Real.cond (hs.length.beq (hj.lift p)) a (hw.zero.lift p)).eq ?_
  intro y
  simp

private theorem lift_array (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (hx : P Γ X) :
    D Γ (fun x => (collect (t x)
      (liftCol (direct (W x)).tab (W x).zero (t x) (X x))).val) := by
  refine columns_array ht (rank_small hk) _ ?_
  intro Δ p i hi _
  exact lift_one (hw.lift p) (ht.lift p)
    (fun y => by rw [p.k]; exact hk _) (hx.lift p) hi

/-- For one fixed output mask, the convolution of rank polynomials is a
polynomial-length fold over two materialized arrays of column handles. -/
private theorem scalar_dot {s : Γ.X → Mask} (hw : P Γ W) (hj : P Γ j)
    (js : Small Γ j) (ha : P Γ A) (hb : P Γ B) (hs : P Γ s)
    (ss : Small Γ (fun x => (s x).length)) :
    P Γ (fun x => (Ranked.dot (direct (W x)).tab (W x).zero (t x) (j x)
      (A x) (B x) (s x) (List.range (j x+1))).val) := by
  have ranks := Real.range (hj.add (Real.num Γ 1) js.succ) js.succ
  have len : Small Γ (fun x => (List.range (j x+1)).length) :=
    js.succ.mono (fun _ => by rw [List.length_range]; exact Nat.le_refl _)
  simp only [dot_fold]
  refine Real.foldr ranks len hw.zero (fun x i acc =>
    Uniform.alu (direct (W x)).tab false (Uniform.alu (direct (W x)).tab true
      (Uniform.read (getCol (A x) i) (s x))
      (Uniform.read (getCol (B x) (j x-i)) (s x))) acc) ?_
  intro Δ p i acc hi hv _
  have a := Real.get (ha.lift p) hi (Real.empty Δ (α := Nat))
  have b := Real.get (hb.lift p) ((hj.lift p).sub hi) (Real.empty Δ (α := Nat))
  have x := Real.read a (hs.lift p) (ss.lift p)
  have y := Real.read b (hs.lift p) (ss.lift p)
  exact Real.alu (hw.lift p) (Real.bool Δ false)
    (Real.alu (hw.lift p) (Real.bool Δ true) x y) hv

private theorem pair_one (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (ha : P Γ A) (hb : P Γ B)
    (hj : P Γ j) (bound : ∀ x, j x ≤ t x) :
    D Γ (fun x => (pairCol (direct (W x)).tab (W x).zero (t x) (A x) (B x) (j x)).val) := by
  let f := fun x s => Ranked.dot (direct (W x)).tab (W x).zero (t x)
    (j x) (A x) (B x) s (List.range (j x+1))
  refine transformed hw ht hk (f := f) (Real.tab ht hk f ?_)
  intro Δ p s hs valid
  have ts := rank_small hk
  exact scalar_dot (t := fun y => t (p.get y)) (hw.lift p) (hj.lift p)
    ((ts.mono bound).lift p) (ha.lift p) (hb.lift p) hs (mask_small (ts.lift p) valid)

private theorem pair_array (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (ha : P Γ A) (hb : P Γ B) :
    D Γ (fun x => (collect (t x)
      (pairCol (direct (W x)).tab (W x).zero (t x) (A x) (B x))).val) := by
  refine columns_array ht (rank_small hk) _ ?_
  intro Δ p i hi bound
  exact pair_one (hw.lift p) (ht.lift p)
    (fun y => by rw [p.k]; exact hk _) (ha.lift p) (hb.lift p) hi bound

private theorem diagonal_array (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (ha : P Γ A) :
    D Γ (fun x => (diagonal (t x) (A x)).val) := by
  refine Real.tab ht hk (fun x s => tick (32*(t x+1)^2+8)
    (Uniform.read (getCol (A x) s.length) s)) ?_
  intro Δ p s hs valid
  have col := Real.get (ha.lift p) hs.length (Real.empty Δ (α := Nat))
  exact Real.read col hs (mask_small ((rank_small hk).lift p) valid)

private theorem combine_arrays (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (ha : P Γ A) (hb : P Γ B) :
    D Γ (fun x => (diagonal (t x) (collect (t x)
      (pairCol (direct (W x)).tab (W x).zero (t x) (A x) (B x))).val).val) := by
  refine Real.share (pair_array hw ht hk ha hb) ?_
  intro Δ p c
  exact diagonal_array (ht.lift p) (fun y => by rw [p.k]; exact hk _) c

/-- Both lifts and the rank products are shared before their indexed
reads. No exponential loop appears in the body of another such loop. -/
theorem product (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (ha : P Γ X) (hb : P Γ Y) :
    D Γ (fun x => (Uniform.product (direct (W x)).tab (W x).zero (t x) (X x) (Y x)).val) := by
  refine Real.share (lift_array hw ht hk ha) ?_
  intro Δ p a
  have kp : ∀ y, t (p.get y) ≤ Δ.k y := fun y => by rw [p.k]; exact hk _
  refine Real.share (lift_array (hw.lift p) (ht.lift p) kp (hb.lift p)) ?_
  intro Θ q b
  exact combine_arrays ((hw.lift p).lift q) ((ht.lift p).lift q)
    (fun y => by rw [q.k]; exact kp _) (a.lift q) b

end DualColoring.Uniform.Bounded.Real
