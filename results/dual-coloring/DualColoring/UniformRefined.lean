import DualColoring.UniformRecursive

/-!
# A separate budget for recursively computed field operations

Only the residual computation pays the scalar price. The setup charge
constructs the recursive engine and never allocates the dense operation
tables. The field order appears solely in the schedule's inverse scans.
-/

attribute [local irreducible] DualColoring.Binary.sampleField

namespace DualColoring.Uniform
open Binary

private theorem one_root {n k q N t : Nat} (hk : k ≤ n) (hn : N ≤ n) (ht : t ≤ k) :
    rootRate q N t + (1080*(t+1)^4*2^t + 16) ≤
      128*(q+1)*(n+1)^3 + 360*(n+1)^2 + 3476*(n+1)^6*2^k := by
  let z := n+1
  have pos : 0 < z := Nat.succ_pos _
  have ne : 1 ≤ z^2 := Nat.one_le_pow _ _ pos
  have lt : t+1 ≤ z := Nat.succ_le_succ (Nat.le_trans ht hk)
  have nt : t ≤ z := by omega
  have nv : N+1 ≤ z := Nat.succ_le_succ hn
  have poly : 256*(N+1)^2 + 16*(t+1) + 64*(t*(t+1)) + 8*t + 16 ≤ 360*z^2 := by
    have u := Nat.pow_le_pow_left nv 2
    have v : t*(t+1) ≤ z^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul nt lt
    have w : z ≤ z^2 := Nat.le_pow (by decide)
    omega
  have search : 640*(N+1)^3 + 336*(t+1)^5 + 1420*(t+1)^6 + 1080*(t+1)^4 ≤
      3476*z^6 := by
    have lift (a b : Nat) (ha : a ≤ z) (hb : b ≤ 6) : a^b ≤ z^6 :=
      Nat.le_trans (Nat.pow_le_pow_left ha b) (Nat.pow_le_pow_right pos hb)
    have a := lift (N+1) 3 nv (by decide)
    have b := lift (t+1) 5 lt (by decide)
    have c := lift (t+1) 6 lt (by decide)
    have d := lift (t+1) 4 lt (by decide)
    omega
  have mult := Nat.mul_le_mul_left (128*(q+1)) (Nat.pow_le_pow_left lt 3)
  have all := Nat.add_le_add (Nat.add_le_add mult poly)
    (Nat.mul_le_mul search (Nat.pow_le_pow_right (by decide : 0 < 2) ht))
  refine Nat.le_trans (Nat.le_of_eq ?_) all
  unfold rootRate moveRate
  generalize 2^t = w
  grind

private theorem remainder {n k q N t : Nat} (hk : k ≤ n) (hn : N ≤ n) (ht : t ≤ k) :
    100*(t+1)^2*2^t + (N * (rootRate q N t + (1080*(t+1)^4*2^t + 16)) +
      64*(t+1)^2) ≤
    128*(q+1)*(n+1)^4 + 424*(n+1)^3 + 3576*(n+1)^7*2^k := by
  let z := n+1
  have pos : 0 < z := Nat.succ_pos _
  have lt : t+1 ≤ z := Nat.succ_le_succ (Nat.le_trans ht hk)
  have a : (t+1)^2 ≤ z^3 :=
    Nat.le_trans (Nat.pow_le_pow_left lt 2) (Nat.pow_le_pow_right pos (by decide))
  have b : (t+1)^2 ≤ z^7 := Nat.le_trans a (Nat.pow_le_pow_right pos (by decide))
  have batch := Nat.mul_le_mul (Nat.le_trans hn (Nat.le_succ n))
    (one_root (q := q) hk hn ht)
  have first := Nat.mul_le_mul (Nat.mul_le_mul_left 100 b)
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  have sum := Nat.add_le_add first (Nat.add_le_add batch (Nat.mul_le_mul_left 64 a))
  refine Nat.le_trans sum (Nat.le_of_eq ?_)
  change 100*z^7*2^k + (z*(128*(q+1)*z^3 + 360*z^2 + 3476*z^6*2^k) + 64*z^3) =
    128*(q+1)*z^4 + 424*z^3 + 3576*z^7*2^k
  generalize 2^k = w
  grind

/-- A bound using the actual field order q and bit count. Only the
scalar-dependent part is charged at the recursive arithmetic price. -/
theorem recursive_by_order {n k : Nat} (hk : k ≤ n) (a : Array Bool) (xs : Vec) :
    let p := 64*(sampleField n).bits^3
    let q := (sampleField n).values.length
    (solveRecursive n k a xs).cost ≤
      p + 1256*(n+1)^3 + (p+1)*(128*(q+1)*(n+1)^4 + 424*(n+1)^3 + 3576*(n+1)^7*2^k) := by
  have bounds := surviving (graph n a) n k hk
  have qeq : (lazyField n).1.tab.q = (sampleField n).values.length := by
    rw [lazy_direct, ← generate_order]
    rfl
  have front : (reduce (graph n a) n k).cost + 256*(n+1)^2 ≤ 1256*(n+1)^3 := by
    have h := reduce_cost (graph n a) n k
    have le : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 3)
    omega
  rw [solveRecursive,dif_pos hk]
  simp only [recursiveRun]
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (Nat.succ_le_succ (lazy_bits n)) ?_)
  · rw [Nat.add_assoc]
    exact Nat.add_le_add (lazy_bits n) front
  · refine Nat.le_trans (residual_cost _ _ _ _ _) ?_
    rw [qeq]
    exact remainder hk bounds.1 bounds.2.1

private theorem no_order (n : Nat) :
    128*((sampleField n).values.length+1)*(n+1)^4 + 424*(n+1)^3 ≤
      2097704*(n+1)^6 := by
  let z := n+1
  have pos : z > 0 := Nat.succ_pos _
  have one : 1 ≤ z^2 := Nat.one_le_pow _ _ pos
  have q : (sampleField n).values.length ≤ 16384*z^2 := by
    have h := (sample_bounds n).2
    rw [Nat.mul_pow] at h
    exact h
  have c : z^3 ≤ z^6 := Nat.pow_le_pow_right pos (by decide)
  have b : (sampleField n).values.length + 1 ≤ 16385*z^2 := by omega
  refine Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 b)) (Nat.mul_le_mul_left 424 c)) ?_
  change 128*(16385*z^2)*z^4 + 424*z^6 ≤ 2097704*z^6
  grind

/-- A split with no dense table setup and a field-independent
exponential coefficient inside the recursive price factor. -/
theorem recursive_refined {n k : Nat} (hk : k ≤ n) (a : Array Bool) (xs : Vec) :
    let p := 64*(sampleField n).bits^3
    (solveRecursive n k a xs).cost ≤
      p + 1256*(n+1)^3 + (p+1)*(2097704*(n+1)^6 + 3576*(n+1)^7*2^k) :=
  Nat.le_trans (recursive_by_order hk a xs)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (no_order n) _)) _)

end DualColoring.Uniform
