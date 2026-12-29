import HeapBounds.SerialMoments

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Integer normalization of the direct price. Offset n counts the
additional low calls beyond the first, and k is the final high run. -/

def hTag : ℕ → Tag
  | 0 => .h0
  | 1 => .h1
  | _ => .h2

def tTag : ℕ → Tag
  | 0 => .t0
  | 1 => .t1
  | _ => .t2

theorem hTag_eq {k : ℕ} (h : k ≤ 2) : value (hTag k) = read k := by
  have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases e with rfl|rfl|rfl <;> rfl

theorem tTag_eq {k : ℕ} (h : k ≤ 2) : value (tTag k) = terminal k := by
  have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases e with rfl|rfl|rfl <;> rfl

def cost (v : Table) (rev : Bool) (i j k : ℕ) : ℤ :=
  let m := mass v rev i j
  (1+k:ℤ)*den v + m .h1 .unit + k*(m .h2 .unit - m .h1 .unit) +
    62*m (tTag k) .unit + 31*(m .reg (hTag k) - m .reg .h0) + 63*m .unit .h0

def scale (n : ℕ) : ℤ := 63^(n+2)

def tail (k : ℕ) (n : ℕ) := List.replicate n Guard.Letter.L ++ High.word k

def run (k n : ℕ) (p : Law) := p.eval fun t => D (tail k n) t.1 t.2

variable {v : Table} {rev : Bool} {i j : ℕ} {p : Law}

theorem cost_eq (h : Aligned v rev i j p) (hi : i ≤ 8) (hj : j ≤ 8) (k : ℕ) (hk : k ≤ 2) :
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

def direct (v : Table) (k : ℕ) : ℕ → Bool → ℕ → ℕ → ℤ
  | 0,r,i,j => 63*cost v r i j k
  | n+1,r,i,j =>
    let m := mass v r i j
    scale n * (63*den v + (m .h2 .unit - m .h1 .unit) + 62*m .fee .unit) +
      63^(n+1)*(den v - m .reg .unit) + direct v k n r i j +
      31*(direct v k n r (i+1) j + direct v k n (!r) j (i+1))

theorem take_step (k n : ℕ) (p : Law) :
    run k (n+1) p =
    (63+p.eval (fun t => inc t.1)+run k n p+
      62*p.eval (fun t => fee t.1)+(1-p.eval (fun t => regular t.1))/63+
      31*(run k n (move p) + run k n (switch (move p))))/63 := by
  have e : tail k (n+1) = .L :: tail k n := by rw [tail,List.replicate_succ,List.cons_append]; rfl
  simp only [run,e,further,div_eq_inv_mul,Dist.add,Dist.const,Dist.mul,Dist.sub]
  rfl

theorem direct_eq (k : ℕ) (hk : k ≤ 2) (n : ℕ) (h : Aligned v rev i j p)
    (hi : i+n ≤ 8) (hj : j+n ≤ 8) :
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
end HeapBounds.Truncation.Concrete.Count.Serial
