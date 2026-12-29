import HeapBounds.EdgeProject

/-! Extend the direct recurrence to arbitrary joint moment tables.
Here the two coordinates may be dependent. The table only needs
ages zero through two, since there are at most three low calls. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option Elab.async false

abbrev Joint := ℕ → ℕ → Tag → Tag → ℤ
def mass (v : Joint) (rev : Bool) (i j : ℕ) (a b : Tag) : ℤ :=
  if rev then v j i b a else v i j a b
def den (v : Joint) := v 0 0 .unit .unit

def Aligned (v : Joint) (rev : Bool) (i j : ℕ) (p : Law) :=
  ∀ h k, i+h ≤ 2 → j+k ≤ 2 → ∀ a b,
    (mass v rev (i+h) (j+k) a b : ℝ) =
      den v * p.eval (fun t => advance (value a) h t.1 * advance (value b) k t.2)

variable {v : Joint} {rev : Bool} {i j : ℕ} {p : Law}

theorem Aligned.swap (h : Aligned v rev i j p) : Aligned v (!rev) j i (switch p) := by
  intro k l hk hl a b
  have e := h l k hl hk b a
  have h' : mass v (!rev) (j+k) (i+l) a b = mass v rev (i+l) (j+k) b a := by cases rev <;> rfl
  rw [h',e]
  change _ = (den v : ℝ) * p.eval (fun t =>
    advance (value a) k t.2 * advance (value b) l t.1)
  simp only [mul_comm]

theorem Aligned.next (h : Aligned v rev i j p) : Aligned v rev (i+1) j (move p) := by
  intro k l hk hl a b
  rw [Nat.add_right_comm,Nat.add_assoc]
  rw [h (k+1) l (by omega) hl,advance]
  change _ = (den v : ℝ) * p.eval (fun t => (P t.1).eval (fun x =>
    advance (value a) k x * advance (value b) l t.2))
  simp only [Dist.scale_right]

theorem Aligned.get (h : Aligned v rev i j p) (hi : i ≤ 2) (hj : j ≤ 2) (a b : Tag) :
    (mass v rev i j a b : ℝ) = den v * p.eval (fun t => value a t.1 * value b t.2) :=
  h 0 0 hi hj a b

theorem Aligned.left (h : Aligned v rev i j p) (hi : i ≤ 2) (hj : j ≤ 2) (a : Tag) :
    (mass v rev i j a .unit : ℝ) = den v * p.eval (fun t => value a t.1) := by
  simpa [value] using h.get hi hj a .unit

theorem Aligned.right (h : Aligned v rev i j p) (hi : i ≤ 2) (hj : j ≤ 2) (b : Tag) :
    (mass v rev i j .unit b : ℝ) = den v * p.eval (fun t => value b t.2) := by
  simpa [value] using h.get hi hj .unit b

def cost (v : Joint) (rev : Bool) (i j k : ℕ) : ℤ :=
  let m := mass v rev i j
  (1+k:ℤ)*den v + m .h1 .unit + k*(m .h2 .unit - m .h1 .unit) +
    62*m (tTag k) .unit + 31*(m .reg (hTag k) - m .reg .h0) + 63*m .unit .h0

theorem cost_eq (h : Aligned v rev i j p) (hi : i ≤ 2) (hj : j ≤ 2) (k : ℕ) (hk : k ≤ 2) :
    (cost v rev i j k : ℝ) = 63 * den v * run k 0 p := by
  have r (x : S31) : read (k+1) x = read 1 x + k * (read 2 x - read 1 x) :=
    Adaptive.step_fee x k
  have a (x y : S31) : regular x * (read k y - read 0 y) =
      regular x * read k y - regular x * read 0 y := mul_sub _ _ _
  unfold cost run
  dsimp only
  push_cast
  rw [h.left hi hj .h1,h.left hi hj .h2,h.left hi hj (tTag k),h.right hi hj .h0,
      h.get hi hj .reg (hTag k),h.get hi hj .reg .h0,tTag_eq hk,hTag_eq hk]
  simp only [tail,List.replicate_zero,List.nil_append,base,r,a,div_eq_inv_mul,
    Dist.add,Dist.const,Dist.mul,Dist.sub,value]
  ring

def direct (v : Joint) (k : ℕ) : ℕ → Bool → ℕ → ℕ → ℤ
  | 0,r,i,j => 63*cost v r i j k
  | n+1,r,i,j =>
    let m := mass v r i j
    scale n * (63*den v + (m .h2 .unit - m .h1 .unit) + 62*m .fee .unit) +
      63^(n+1)*(den v - m .reg .unit) + direct v k n r i j +
      31*(direct v k n r (i+1) j + direct v k n (!r) j (i+1))

theorem direct_eq (k : ℕ) (hk : k ≤ 2) (n : ℕ) (h : Aligned v rev i j p)
    (hi : i+n ≤ 2) (hj : j+n ≤ 2) :
    (direct v k n rev i j : ℝ) = scale n * den v * run k n p := by
  induction n generalizing rev i j p with
  | zero =>
    rw [direct]
    push_cast
    rw [cost_eq h hi hj k hk]
    unfold scale
    push_cast
    ring
  | succ n ih =>
    rw [direct]
    dsimp only
    push_cast
    rw [ih h (by omega) (by omega),ih h.next (by omega) (by omega),
        ih h.next.swap (by omega) (by omega),take_step]
    have a := h.left (by omega) (by omega)
    rw [a .h2,a .h1,a .fee,a .reg]
    simp only [value,inc,Dist.sub,scale]
    push_cast
    simp only [pow_succ]
    ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
