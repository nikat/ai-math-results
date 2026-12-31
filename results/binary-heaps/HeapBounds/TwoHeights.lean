import HeapBounds.ShortGrid
import HeapBounds.TailTerminal

/-!
# An accelerated height tail for the eight prices

The second difference of the two-height estimate has an explicit
summable majorant. Only the known one-letter bounds are needed. The
arithmetic evaluation of the finite sums is a separate calculation.
-/
namespace HeapBounds.TwoHeights
open Truncation Truncation.Routing Terminal Upper.Nav
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option Elab.async false

def change (f : Pay) (d : ℕ) :=
  Terminal.total f (d+1) [] - 2*Terminal.total f d []

theorem change_slope {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    |change f d - unitSlope f d| ≤ L*half d/256 := by
  have p := (abs_nonneg _).trans (h [] false)
  have b := gain_initial (Terminal.total_bound h d) (size d) 0
  change |gain (Terminal.total f d) (size d) 0 [] - unitSlope f d| ≤ _ at b
  rw [change,total_step,grow_nil,add_sub_cancel_left]
  exact b.trans (by linarith only [mul_le_mul_of_nonneg_left (size_high d) p])

theorem change_step {f : Pay} {L : ℝ} (h : Lipschitz f L) (d : ℕ) :
    |change f (d+1)-change f d| ≤ L*half d*(1+(7*(d:ℝ)+4)/256) := by
  have p := (abs_nonneg _).trans (h [] false)
  have u := abs_le.mp (change_slope h d)
  have v := abs_le.mp (change_slope h (d+1))
  have a := abs_le.mp (slope_step h d)
  rw [half_step] at v
  rw [abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,a.1,a.2,mul_nonneg p (half_pos d).le]

/-- The second difference after canceling the first-order tail. -/
theorem marginal {f : Pay} (h : Lipschitz f (3/128)) (d : ℕ) :
    |2*iter 8 f (d+2) [] - 3*iter 8 f (d+1) [] + iter 8 f d []| ≤
      (2364+84*((d:ℝ)+9))/4^(d+9) := by
  have b := change_step h d
  have e : change f (d+1) - change f d =
      (2:ℝ)^(d+1)*(2*iter 8 f (d+2) [] - 3*iter 8 f (d+1) [] + iter 8 f d []) := by
    simp only [change,Terminal.total,Nat.add_assoc,show 1+1=2 by decide,pow_add]
    ring
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(d+1))] at b
  apply ((le_div_iff₀' (by positivity : (0:ℝ)<2^(d+1))).mpr b).trans
  rw [half,one_div_pow,pow_succ 2 d,pow_add 4 d 9,
    show (4:ℝ)^d = 2^d * 2^d by rw [←mul_pow]; norm_num]
  exact le_of_eq (by field_simp; ring)

/-- Isolate the part of the ordinary navigation increment beyond K-5. -/
theorem extra (k : ℕ) (h : 6 ≤ k) :
    0 ≤ fixedLayer k - ((k:ℝ)-5) ∧
      fixedLayer k - ((k:ℝ)-5) ≤ (k:ℝ)/2^k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' h
  have p := (ShortGrid.carry_range d).1
  have q := (ShortGrid.carry_range d).2
  have r : (1:ℝ) ≤ 2^(d+6) := one_le_pow₀ (by norm_num)
  have s : (2:ℝ)^(d+6) ≤ 2^(d+7)-1 := by
    rw [show d+7=d+6+1 by omega,pow_succ _ (d+6)]
    linarith
  have a := one_div_le_one_div_of_le (by positivity) s
  have c : carry d ≤ (d:ℝ)+6 := by linarith only [q]
  have y := mul_le_mul c a (by have := r.trans s; positivity)
    (by positivity : (0:ℝ) ≤ d+6)
  rw [layer,Upper.Nav.high,Nat.cast_add,Nat.cast_ofNat]
  rw [←div_eq_mul_one_div ((d:ℝ)+6)] at y
  have n : 0 ≤ 1/((2:ℝ)^(d+7)-1) := one_div_nonneg.mpr (by linarith only [s,r])
  constructor <;> linarith only [mul_nonneg p n,y]

theorem navigation {k : ℕ} (h : 6 ≤ k) :
    |2*fixed (k+1)-3*fixed k+fixed (k-1)-1/2^(k+1)| ≤ (k:ℝ)/4^k := by
  have a := extra k h
  have b := extra (k+1) (by omega)
  have e := fixed_delta k (by omega)
  have f := fixed_delta (k-1) (by omega)
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega] at f
  rw [Nat.cast_succ,pow_succ] at b
  rw [pow_add] at e
  rw [pow_succ] at f
  rw [pow_succ,show (4:ℝ)^k = 2^k * 2^k by rw [←mul_pow]; norm_num,abs_le]
  have r : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  obtain ⟨al,au⟩ := a
  obtain ⟨bl,bu⟩ := b
  field_simp at e f au bu
  have p : (0:ℝ) ≤ 2^k := by positivity
  constructor <;> field_simp <;>
    linarith only [congrArg ((2:ℝ)^k * ·) e,congrArg ((2:ℝ)^k * ·) f,
      mul_le_mul_of_nonneg_left al p,mul_le_mul_of_nonneg_left bl p,au,bu,r]

/-! Combine the eight routed prices at height eight. -/
open Truncation.Concrete Truncation.Concrete.Boundary Pricing ShortGrid Amortized

def liftPay (j : ℕ) (f : Pay) (r : ℝ) : Pay := fun w => iter j f (8-j) w * r

theorem iter_join (j i d : ℕ) (f : Pay) :
    iter (j+i) (iter j f i) d = iter j f (i+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iter,ih,Nat.add_assoc j i d]; rfl

theorem lift_eval (j : ℕ) (f : Pay) (r : ℝ) (k : ℕ) (hj : j ≤ 8) (hk : 8 ≤ k) :
    iter 8 (liftPay j f r) (k-8) [] = iter j f (k-j) [] * r := by
  unfold liftPay
  rw [ShortGrid.scale,show k-j=8-j+(k-8) by omega,
    ←iter_join,show j+(8-j)=8 by omega]

def combined (d : Kernels) : Pay := fun w =>
  liftPay 5 d.ordinary.total (1/64) w + liftPay 5 d.firstFive.diff scale5 w +
  (liftPay 6 d.g6.diff (y/128) w + liftPay 7 d.g7.diff (q7/256) w +
    liftPay 8 d.g8.diff (q8/512) w) +
  (liftPay 6 d.j6.diff (scale6*accept6) w + liftPay 7 d.j7.diff scale7 w +
    liftPay 8 d.j8.diff scale8 w)

theorem split (d : Kernels) (k : ℕ) (hk : 8 ≤ k) :
    d.series.sum k = fixed k + b63/64 + iter 8 (combined d) (k-8) [] := by
  unfold combined
  simp only [Sequences.sum,Kernels.series,baseSeq,changeSeq,iter_add]
  rw [lift_eval _ _ _ k (by decide) hk,lift_eval _ _ _ k (by decide) hk,
    lift_eval _ _ _ k (by decide) hk,lift_eval _ _ _ k (by decide) hk,
    lift_eval _ _ _ k (by decide) hk,lift_eval _ _ _ k (by decide) hk,
    lift_eval _ _ _ k (by decide) hk,lift_eval _ _ _ k (by decide) hk]
  ring

theorem lift_bound {f : Pay} {L r : ℝ} (j : ℕ) (h : Lipschitz f L) (p : 0 ≤ r) :
    Lipschitz (liftPay j f r) (L/2^(8-j)*r) := by
  intro w a
  unfold liftPay
  rw [←sub_mul,abs_mul,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_right (h.iter_bound j (8-j) w a) p

theorem add_bound {f g : Pay} {u v : ℝ} (x : Lipschitz f u) (y : Lipschitz g v) :
    Lipschitz (fun w => f w + g w) (u+v) := by
  intro w a
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (x w a) (y w a))

theorem combined_bound (p : Populations) : Lipschitz (combined p.kernels) (3/128) := by
  have u₅ : Bound run5 11 := cost5.machine _
  have u₆ : Bound run6 13 := cost6.machine _
  have u₇ : Bound run7 15 := cost7.machine _
  have u₈ : Bound run8 17 := cost8.machine _
  have hy := supply.1
  have hv := supply.2.2.1
  have h7 := supply.2.2.2.1
  have h8 := supply.2.2.2.2.1
  have hw : 0 < w6 := by unfold w6; positivity
  have hw' : 0 < w7 := by unfold w7; positivity
  have h6 : 0 < accept6 := by rw [accept6_exact]; positivity
  have base : Lipschitz p.kernels.ordinary.total 11 := by
    intro w a
    have h := lawFee (k := 5) (F := 51) u₅ (by decide) (by norm_num) p.base w a
    change Rise (p.kernels.ordinary.total w) (p.kernels.ordinary.total (w++[a])) 11 at h
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2]
  have af := lift_bound (r := scale5) 5
    (firstFee (k := 5) u₅ (by decide) (by norm_num [finishBound]) (thirtyOne.initial p.first5))
    (by unfold scale5; positivity)
  have g := add_bound (add_bound
    (lift_bound (r := y/128) 6
      (mergeFee (k := 6) u₆ (by decide) (by norm_num [finishBound]) (layer5.form p.guard6))
      (by positivity))
    (lift_bound (r := q7/256) 7
      (mergeFee (k := 7) u₇ (by decide) (by norm_num [finishBound]) (layer6.form p.guard7))
      (by positivity)))
    (lift_bound (r := q8/512) 8
      (mergeFee (k := 8) u₈ (by decide) (by norm_num [finishBound]) (layer7.form p.guard8))
      (by positivity))
  have j := add_bound (add_bound
    (lift_bound (r := scale6*accept6) 6
      (firstFee (k := 6) u₆ (by decide) (by norm_num [finishBound]) (layer5.initial p.first6))
      (by unfold scale6; positivity))
    (lift_bound (r := scale7) 7
      (firstFee (k := 7) u₇ (by decide) (by norm_num [finishBound]) (layer6.initial p.first7))
      (by unfold scale7; positivity)))
    (lift_bound (r := scale8) 8
      (firstFee (k := 8) u₈ (by decide) (by norm_num [finishBound]) (layer7.initial p.first8))
      (by unfold scale8; positivity))
  have a := add_bound (add_bound (add_bound
    (lift_bound (r := 1/64) 5 base (by norm_num)) af) g) j
  intro w x
  exact (a w x).trans (by
    norm_num [scale5,scale6,scale7,scale8,accept6_exact,q7,q8,w7,w6,v,t,Pricing.x,y,z])

/-- The extrapolated value at the later of the two heights. -/
def corrected (k : ℕ) :=
  2*kernels.series.sum k - kernels.series.sum (k-1) + 1/2^k

def radius (k : ℕ) := 128*((k:ℝ)+32)/4^k

theorem step {k : ℕ} (h : 9 ≤ k) :
    |corrected (k+1)-corrected k| ≤ (2364+85*(k:ℝ))/4^k := by
  have a := abs_le.mp (navigation (k:=k) (by omega))
  have b := marginal (combined_bound populations) (k-9)
  change |2*iter 8 (combined kernels) (k-9+2) [] -
    3*iter 8 (combined kernels) (k-9+1) [] + iter 8 (combined kernels) (k-9) []| ≤ _ at b
  rw [show k-9+2=k+1-8 by omega,show k-9+1=k-8 by omega,show k-9+9=k by omega,
    show ((k-9:ℕ):ℝ)+9=k by exact_mod_cast (show k-9+9=k by omega),
    show k-9=k-1-8 by omega,abs_le] at b
  rw [corrected,corrected,show k+1-1=k by omega,
    split _ _ (show 8 ≤ k+1 by omega),split _ _ (show 8 ≤ k by omega),
    split _ _ (show 8 ≤ k-1 by omega),abs_le]
  have e : (1:ℝ)/2^k = 2*(1/2^(k+1)) := by rw [pow_succ]; field_simp
  rw [e]
  simp only [div_eq_mul_inv] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

open Filter Topology

theorem corrected_limit : Tendsto corrected atTop (𝓝 coefficient) := by
  have back : Tendsto (fun k : ℕ => k-1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    omega
  have small : Tendsto (fun k : ℕ => (1:ℝ)/2^k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ordinary_tail_zero
    · intro k
      positivity
    · intro k
      rw [ordinaryTail,pow_succ]
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have h := ((coefficient_limit.1.const_mul 2).sub
    (coefficient_limit.1.comp back)).add small
  rw [show (2:ℝ)*coefficient-coefficient+0=coefficient by ring] at h
  exact h

/-- At two successive heights the leading tail cancels. This estimate
    is for the exact same coefficient as the public theorem. -/
theorem accelerated (k : ℕ) (hk : 9 ≤ k) :
    |coefficient - (2*kernels.series.sum k - kernels.series.sum (k-1) + 1/2^k)| ≤
      128*((k:ℝ)+32)/4^k := by
  apply limit_drift (T:=radius) (K:=k) corrected_limit (fun _ _ => by unfold radius; positivity)
  intro j hj
  apply (step (hk.trans hj)).trans
  rw [radius,radius,pow_succ,Nat.cast_succ]
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) j]

theorem at50 :
    |coefficient - corrected 50| ≤ 9/10^27 :=
  (accelerated 50 (by decide)).trans (by norm_num)

theorem at64 :
    |coefficient - corrected 64| ≤ 37/10^36 :=
  (accelerated 64 (by decide)).trans (by norm_num)

#print axioms change_step
#print axioms marginal
#print axioms navigation
#print axioms TwoHeights.split
#print axioms combined_bound
#print axioms step
#print axioms accelerated
#print axioms at50
#print axioms at64

end
end HeapBounds.TwoHeights
