import HeapBounds.Replacement

/-!
# First and second moments of the inventory

Every constructor of
Forecast now propagates O(2^(-k)) bias and second moment around the
planned value. No uniform lower bound on an empirical pool is assumed.
-/
namespace HeapBounds.Inventory
open Filter Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace Bias

def Small (f : ℕ → ℝ) : Prop := ∃ b : ℝ, ∀ᶠ k in atTop, f k ≤ b / 2^k

namespace Small
variable {f g : ℕ → ℝ}

theorem rem (b : ℝ) : Small (fun k => b / 2^k) :=
  ⟨b, Eventually.of_forall (fun _ => le_rfl)⟩

theorem zero : Small (fun _ => 0) := by simpa using rem 0

theorem mono (h : Small f) (a : ∀ᶠ k in atTop, g k ≤ f k) : Small g := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,?_⟩
  filter_upwards [a,hb] with k hk hh
  exact hk.trans hh

theorem bound (h : Small f) (a : ∀ k, g k ≤ f k) : Small g :=
  h.mono (Eventually.of_forall a)

theorem add (hf : Small f) (hg : Small g) : Small (fun k => f k + g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with k h₁ h₂
  rw [add_div]
  exact add_le_add h₁ h₂

theorem scale (hf : Small f) (a : ℝ) (ha : 0 ≤ a) : Small (fun k => a*f k) := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨a*b,?_⟩
  filter_upwards [hb] with k h
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h ha

theorem sum {ι : Type} [Fintype ι] {a : ι → ℕ → ℝ} (h : ∀ i, Small (a i)) :
    Small (fun k => ∑ i, a i k) := by
  classical
  suffices ∀ s : Finset ι, Small (fun k => ∑ i ∈ s, a i k) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s h' ih => simpa only [sum_insert h'] using (h i).add ih

end Small

def Square (X : Count) : Prop := Small (fun k => avg (fun s => (X k s)^2))

structure Accurate (X : Count) (x : ℝ) : Prop where
  mean : Small (fun k => |avg (X k)-x|)
  square : Square (fun k s => X k s-x)

variable {X Y D : Count} {x y d B : ℝ}

theorem mean_abs {k : ℕ} (f : Sample k → ℝ) :
    |avg f| ≤ avg (fun s => |f s|) := by
  unfold avg
  simp only [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

namespace Square

theorem add (u : Square X) (v : Square Y) : Square (fun k s => X k s+Y k s) := by
  unfold Square at *
  apply ((u.add v).scale 2 (by norm_num)).bound
  intro k
  rw [← avg_add,← avg_scale]
  apply avg_mono
  intro s
  nlinarith only [sq_nonneg (X k s-Y k s)]

theorem scale (u : Square X) (a : ℝ) : Square (fun k s => a*X k s) := by
  unfold Square at *
  simpa only [mul_pow,avg_scale] using u.scale (a^2) (sq_nonneg _)

theorem factor (u : Square X) (h : ∀ k s, |Y k s| ≤ B) :
    Square (fun k s => Y k s*X k s) := by
  unfold Square at *
  apply (u.scale (B^2) (sq_nonneg _)).bound
  intro k
  rw [← avg_scale]
  apply avg_mono
  intro s
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h k s).trans (le_abs_self _))) (sq_nonneg _)

theorem cross (u : Square X) (v : Square Y) (h : ∀ k s, |Y k s| ≤ B) :
    Accurate (fun k s => Y k s*X k s) 0 := by
  refine ⟨?_, by simpa only [sub_zero] using u.factor h⟩
  unfold Square at *
  apply (u.add v).bound
  intro k
  rw [sub_zero,← avg_add]
  apply (mean_abs _).trans
  apply avg_mono
  intro s
  rw [abs_le]
  constructor <;> nlinarith only [sq_nonneg (X k s-Y k s), sq_nonneg (X k s+Y k s),
    sq_nonneg (X k s),sq_nonneg (Y k s)]

end Square

namespace Accurate

theorem const (x : ℝ) : Accurate (fun _ _ => x) x := by
  constructor <;> simp [Square,avg_const,Small.zero]

theorem add (u : Accurate X x) (v : Accurate Y y) :
    Accurate (fun k s => X k s+Y k s) (x+y) := by
  constructor
  · apply (u.mean.add v.mean).bound
    intro k
    rw [avg_add,add_sub_add_comm]
    exact abs_add_le _ _
  · simpa only [add_sub_add_comm] using u.square.add v.square

theorem scale (u : Accurate X x) (a : ℝ) :
    Accurate (fun k s => a*X k s) (a*x) := by
  constructor
  · simpa only [avg_scale, ← mul_sub, abs_mul] using u.mean.scale |a| (abs_nonneg _)
  · simpa only [← mul_sub] using u.square.scale a

theorem sub (u : Accurate X x) (v : Accurate Y y) :
    Accurate (fun k s => X k s-Y k s) (x-y) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using u.add (v.scale (-1))

theorem rounding {C : ℝ} (h : ∀ᶠ k in atTop, ∀ s, |X k s| ≤ C / (2:ℝ)^k) :
    Accurate X 0 := by
  constructor
  · refine ⟨C,?_⟩
    filter_upwards [h] with k hk
    rw [sub_zero]
    exact (mean_abs _).trans ((avg_mono hk).trans_eq (avg_const _))
  · refine ⟨C^2,?_⟩
    filter_upwards [h] with k hk
    rw [← avg_const (k:=k) (C^2/(2:ℝ)^k)]
    apply avg_mono
    intro s
    rw [sub_zero]
    have t := sq_le_sq.mpr ((hk s).trans (le_abs_self _))
    rw [div_pow] at t
    exact t.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [show 1 ≤ (2:ℝ)^k from one_le_pow₀ (by norm_num)]))

theorem perturb (u : Accurate X x) {C : ℝ}
    (h : ∀ᶠ k in atTop, ∀ s, |Y k s-X k s| ≤ C / (2:ℝ)^k) : Accurate Y x := by
  have e := rounding (X:=fun k s => Y k s-X k s) h
  simpa only [sub_add_cancel, zero_add] using e.add u


/-- On a wrong branch the squared error pays for the entire overrun. -/
theorem separated (u : Accurate X x) (v : Accurate Y y) (lt : x < y) :
    Accurate (fun k s => min (X k s) (Y k s)) x := by
  let R : Count := fun k s => min (X k s) (Y k s)-X k s
  let U : Count := fun k s => X k s-Y k s-(x-y)
  have g : 0 < y-x := sub_pos.mpr lt
  have hU : Square U := (u.sub v).square
  have point (k : ℕ) (s : Sample k) :
      (y-x)*|R k s| ≤ (U k s)^2 ∧ (R k s)^2 ≤ (U k s)^2 := by
    unfold U R
    rcases le_total (X k s) (Y k s) with l|l
    · rw [min_eq_left l,sub_self,abs_zero,mul_zero]
      simpa using sq_nonneg (X k s-Y k s-(x-y))
    · rw [min_eq_right l,abs_of_nonpos (sub_nonpos.mpr l)]
      constructor <;> nlinarith only [sq_nonneg (y-x),sq_nonneg (X k s-Y k s),
        mul_nonneg (sub_nonneg.mpr l) g.le]
  have e : Accurate R 0 := by
    unfold Square at hU
    constructor
    · apply (hU.scale (y-x)⁻¹ (by positivity)).bound
      intro k
      rw [sub_zero,← avg_scale]
      apply (mean_abs _).trans
      exact avg_mono fun s => (le_inv_mul_iff₀ g).mpr (point k s).1
    · apply hU.bound
      intro k
      exact avg_mono fun s => by simpa only [sub_zero] using (point k s).2
  simpa only [R,sub_add_cancel,zero_add] using e.add u

theorem minimum (u : Accurate X x) (v : Accurate Y y) (ne : x ≠ y) :
    Accurate (fun k s => min (X k s) (Y k s)) (min x y) := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le]
    exact u.separated v h
  · rw [min_eq_right h.le]
    simpa only [min_comm] using v.separated u h

/-- Center the two factors on the actual denominator. Only Y/D must
    be bounded. D can vanish on an arbitrary set of permutations. -/
theorem quota (u : Accurate X x) (v : Accurate Y y) (w : Accurate D d) (hd : 0 < d)
    (h : ∀ k s, 0 ≤ Y k s ∧ Y k s ≤ D k s) :
    Accurate (fun k s => X k s*Y k s/D k s) (x*y/d) := by
  let A := x/d
  let C := y/d
  let Q : Count := fun k s => Y k s/D k s
  have ha : A*d=x := div_mul_cancel₀ _ hd.ne'
  have hc : C*d=y := div_mul_cancel₀ _ hd.ne'
  have q (k : ℕ) (s : Sample k) : |Q k s| ≤ 1 ∧ Q k s*D k s = Y k s := by
    obtain ⟨a,b⟩ := h k s
    unfold Q
    rcases (a.trans b).eq_or_lt with e|e
    · have z : Y k s = 0 := by linarith
      simp [z]
    rw [abs_of_nonneg (div_nonneg a e.le),div_le_iff₀ e,one_mul,div_mul_cancel₀ _ e.ne']
    exact ⟨b,rfl⟩
  have q₁ : Square (fun k s => Q k s-C) := by
    have r := (v.square.add ((w.square.factor (Y:=Q) (B:=1)
      (fun k s => (q k s).1)).scale (-1))).scale d⁻¹
    convert r using 1
    funext k s
    rw [← div_eq_inv_mul,eq_div_iff hd.ne']
    linarith only [hc,(q k s).2]
  have p := u.sub (w.scale A)
  rw [ha, sub_self] at p
  have p₁ : Square (fun k s => X k s-A*D k s) := by simpa only [sub_zero] using p.square
  have t := p₁.cross q₁ (B:=1+|C|) (fun k s =>
    (abs_sub _ _).trans (add_le_add (q k s).1 le_rfl))
  have r := (t.add (u.scale C)).add ((v.sub (w.scale C)).scale A)
  rw [hc,sub_self,mul_zero,add_zero,zero_add] at r
  convert r using 1
  · funext k s
    rw [mul_div_assoc,show Y k s / D k s = Q k s by rfl]
    rw [← (q k s).2]
    ring
  · unfold C
    ring

theorem noise (n : Noise) : Accurate n.value 0 := by
  have e (k : ℕ) : avg (n.value k) = 0 := by
    unfold Noise.value
    simp only [div_eq_inv_mul,avg_scale,avg_sum (n.term k),n.centered,sum_const_zero,mul_zero]
  constructor
  · simpa only [e,sub_self,abs_zero] using Small.zero
  · exact ⟨n.bound^2, Eventually.of_forall (fun k => by simpa only [sub_zero] using n.second k)⟩

theorem update (u : Accurate X x) (p : Update Y X) : Accurate Y x := by
  have e := u.add (noise p.noise)
  rw [add_zero] at e
  exact e.perturb p.budget

end Accurate
end Bias

open Bias

theorem Forecast.accurate {X x} (h : Forecast X x) : Accurate X x := by
  induction h with
  | const c => exact .const c
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | scale c _ a => exact a.scale c
  | minimum _ _ n a b => exact a.minimum b n
  | quota _ _ _ h f a b c => exact a.quota b c h (fun k s => (f k s).2.2)
  | round _ h a =>
    apply a.perturb (C:=1)
    refine Eventually.of_forall fun k s => ?_
    obtain ⟨p,q⟩ := Inventory.rounding k (h k s)
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ 1/(2:ℝ)^k by positivity]
  | step _ p a => exact a.update p


/-- A height-dependent bounded price needs only the bias estimate. -/
theorem Forecast.weighted {X x} (h : Forecast X x) {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ k, |f k| ≤ B) : Small (fun k => |(avg (X k)-x)*f k|) := by
  apply (h.accurate.mean.scale |B| (abs_nonneg _)).bound
  intro k
  rw [abs_mul,mul_comm |B|]
  exact mul_le_mul_of_nonneg_left ((hf k).trans (le_abs_self _)) (abs_nonneg _)

/-- The finite and ideal bills differ by O(1) before normalization. -/
theorem Mix.bias {actual ideal pool mass} (m : Mix actual ideal pool mass)
    (hp : Forecast pool mass) : Small (fun k => |actual k-ideal (k-1)|) := by
  have extra := Small.sum (a:=fun i k => |(avg (m.freq i k)-m.weight i)*m.price i k|)
    (fun i => (m.predicted i).weighted (m.bounded i))
  apply ((hp.weighted m.single).add extra).mono
  filter_upwards [m.finite,m.fixed] with k ha hi
  rw [ha,hi,add_sub_add_comm,add_sub_add_comm (m.common k),sub_self,zero_add,
    ← sub_mul,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  simp only [← sub_mul]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

#print axioms Forecast.accurate
#print axioms Mix.bias
end
end HeapBounds.Inventory
