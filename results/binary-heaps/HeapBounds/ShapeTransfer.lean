import HeapBounds.ShortGrid
import HeapBounds.ShapeAllocation

/-!
# A single finite continuation for each input size

Compare the incomplete tree, conditional on every inventory, to the
cost of assigning the same perfect continuation to every output. The
difference is determined by the certified height tail and the binary
digits, up to an explicit uniform error. The final theorem allows an
arbitrary finite law of the inventory and its formation price.
-/
namespace HeapBounds.ShapeTransfer
open Truncation Truncation.Concrete Truncation.Concrete.Boundary Truncation.Routing
open Forest Allocation SideRouting Terminal ShapeCost
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option Elab.async false

/-- Number of levels above each terminal in the hypothetical perfect
    continuation. The number of slots is no smaller than the inventory. -/
def levels (s : ℕ) := s+1

theorem enough (m s : ℕ) : blocks m s ≤ 2^levels s := by
  have h : Path.volume m s < 512*2^levels s := by
    have p := Nat.mod_lt m (by positivity : 0 < 2^(s+9))
    unfold Path.volume levels
    rw [pow_succ 2 s]
    rw [pow_add] at p ⊢
    omega
  rw [Forest.volume] at h
  omega

theorem side_tail (d : ℕ) :
    |2^d*index d - U d - 2^d*512*(coefficient-kernels.series.sum (8+d))| ≤ 16 := by
  have b : 2^d*index d = U d+d+2 := by rw [index]; field_simp
  have s := ShortGrid.signed_tail (8+d) (by omega)
  have p : (0:ℝ)<2^(8+d+1) := by positivity
  have t := (div_le_iff₀ p).mp s.1
  have u := (le_div_iff₀ p).mp s.2
  rw [Nat.cast_add,Nat.cast_ofNat,pow_succ,pow_add] at t u
  rw [b,abs_le]
  constructor <;> linarith only [t,u]

variable {ι : Type} [Fintype ι]

/-- Sum of perfect-side prices for 2^d times the actual inventory. -/
def terminalSum (f : ι → Pay) (d : ℕ) (counts : ι → ℕ) :=
  ∑ y, (counts y:ℝ)*total (f y) d []

theorem terminal_tail {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {d : ℕ}
    (u : Prices f L a c d) (counts : ι → ℕ) :
    |(2:ℝ)^d * (∑ y, (counts y:ℝ)*c y) - terminalSum f d counts| ≤
      (∑ y, counts y : ℕ) * L := by
  rw [terminalSum,Finset.mul_sum,←Finset.sum_sub_distrib,Nat.cast_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [mul_left_comm,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    u.empty,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (u.slope y) (Nat.cast_nonneg _)

/-- Assign each output its own marginal price in a hypothetical
    continuation of d perfect levels, including its share of ordinary
    work. No divisibility condition on N is needed. -/
def test (f : ι → Pay) (N d : ℕ) (counts : ι → ℕ) :=
  ((N:ℝ)*U d + terminalSum f d counts)/2^d

theorem test_eq (f : ι → Pay) (N d : ℕ) (counts : ι → ℕ) :
    test f N d counts = (N:ℝ)*U d/2^d + ∑ y, (counts y:ℝ)*iter 8 (f y) d [] := by
  rw [test,add_div,terminalSum]
  congr 1
  rw [div_eq_iff (by positivity),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  unfold Terminal.total
  ring

theorem compare {f : ι → Pay} {L : ℝ} {a c : ι → ℝ} {d : ℕ} (u : Prices f L a c d)
    (hl : 0 ≤ L) {N : ℕ} {counts : ι → ℕ} (h : ∑ y, counts y = N) (small : N ≤ 2^d) :
    |((N:ℝ)*index d+∑ y, (counts y:ℝ)*c y) - test f N d counts -
      N*512*(coefficient-kernels.series.sum (8+d))| ≤ L+16 := by
  have b := abs_le.mp (terminal_tail u counts)
  rw [h] at b
  have t := abs_le.mp (side_tail d)
  have p : (0:ℝ) ≤ N := by positivity
  have v : (N:ℝ) ≤ 2^d := by exact_mod_cast small
  have k := mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ L+16)
  rw [test,abs_le]
  constructor <;> field_simp <;>
    linarith only [b.1,b.2,mul_le_mul_of_nonneg_left t.1 p,
      mul_le_mul_of_nonneg_left t.2 p,k]

def error (ι : Type) [Fintype ι] (L : ℝ) := budget L (allowance ι) + (L+16)

theorem uniform {f : ι → Pay} {L : ℝ} (hl : 0 ≤ L) (hf : ∀ z, Lipschitz (f z) L)
    {m s : ℕ} {counts : ι → ℕ} (hs : 0 < s) (h : ∑ y, counts y = blocks m s)
    {t : ℕ → ι → ℕ} (z : Rounded (Finset.range s) (slots m) counts t) :
    |Forest.charge f m s (laws t) + correction m (s+9) -
      test f (blocks m s) (levels s) counts -
      blocks m s*512*(coefficient-kernels.series.sum (8+levels s))| ≤ error ι L := by
  have u := prices hf (levels s)
  have v := abs_le.mp (conditional u hl (Nat.le_succ s) hs h z)
  have b := abs_le.mp (ShapeTransfer.compare u hl h (enough m s))
  rw [error,abs_le]
  constructor <;> linarith only [v.1,v.2,b.1,b.2]

theorem residual {n s : ℕ} (a : 2^(s+9) ≤ n+1) (b : n+1 < 2^(s+1+9)) :
    |((n:ℝ) - blocks (n+1) s*512)*coefficient| ≤ 2044 := by
  have h := Forest.volume (n+1) s
  rw [Path.start a b,Path.volume] at h
  have u := Nat.mod_lt (n+1) (by positivity : 0 < 2^(0+9))
  have l : (blocks (n+1) s:ℝ)*512 ≤ n :=
    by exact_mod_cast (show blocks (n+1) s*512 ≤ n by omega)
  have r : (n:ℝ) ≤ blocks (n+1) s*512+1022 :=
    by exact_mod_cast (show n ≤ blocks (n+1) s*512+1022 by omega)
  have p : 0 ≤ coefficient := by linarith only [coefficient_limit.2.1]
  have q : coefficient ≤ 2 := by linarith only [coefficient_limit.2.2]
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr l) p)]
  exact (mul_le_mul (show (n:ℝ)-blocks (n+1) s*512 ≤ 1022 by linarith only [r]) q p
    (by norm_num)).trans (by norm_num)

variable {Ω : Type} [Fintype Ω]

theorem average_shift (w : Ω → ℝ) (hw : Forest.Law w)
    (x y : Ω → ℝ) (A B : ℝ) :
    average w (fun i => x i+A-y i-B) = average w x + A - average w y - B := by
  simp only [average,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.sum_mul,hw.mass,one_mul]

/-- The finite law here may include all formation outcomes. The only
    input specific to the inventory method is the error b of the
    finite continuation, with formation charged on both sides. R is
    the mean price of the residual tree, including its later visits. -/
theorem mean {f : ι → Pay} {L : ℝ} (hl : 0 ≤ L) (hf : ∀ z, Lipschitz (f z) L)
    {n s : ℕ} (hs : 0 < s) (lo : 2^(s+9) ≤ n+1) (hi : n+1 < 2^(s+1+9))
    {w : Ω → ℝ} (hw : Forest.Law w)
    (counts : Ω → ι → ℕ) (h : ∀ i, ∑ y, counts i y = blocks (n+1) s)
    (t : Ω → ℕ → ι → ℕ)
    (z : ∀ i, Rounded (Finset.range s) (slots (n+1)) (counts i) (t i))
    (formation : Ω → ℝ) (R b : ℝ)
    (batch : |average w (fun i => formation i +
        test f (blocks (n+1) s) (levels s) (counts i)) -
        blocks (n+1) s*512*kernels.series.sum (8+levels s)| ≤ b) :
    |average w (fun i => formation i + Forest.charge f (n+1) s (laws (t i))) +
        R - coefficient*n + correction (n+1) (s+9)| ≤ b + |R| + error ι L + 2044 := by
  let x := fun i => formation i + Forest.charge f (n+1) s (laws (t i))
  let y := fun i => formation i + test f (blocks (n+1) s) (levels s) (counts i)
  let A := correction (n+1) (s+9)
  let B := (blocks (n+1) s:ℝ)*512*(coefficient-kernels.series.sum (8+levels s))
  have u (i) : |x i+A-y i-B| ≤ error ι L := by
    have e := abs_le.mp (uniform hl hf hs (h i) (z i))
    rw [abs_le]
    unfold x y A B
    constructor <;> linarith only [e.1,e.2]
  have v := average_bound hw u
  rw [average_shift w hw x y A B,abs_le] at v
  unfold x y A B at v
  have a := abs_le.mp batch
  have c := abs_le.mp (residual lo hi)
  rw [abs_le]
  constructor <;> linarith only [v.1,v.2,a.1,a.2,c.1,c.2,le_abs_self R,neg_le_abs R]

#print axioms enough
#print axioms side_tail
#print axioms terminal_tail
#print axioms test_eq
#print axioms ShapeTransfer.compare
#print axioms uniform
#print axioms residual
#print axioms ShapeTransfer.mean

end
end HeapBounds.ShapeTransfer
