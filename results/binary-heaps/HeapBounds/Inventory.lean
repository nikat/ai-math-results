import HeapBounds.Accounting

/-!
Limits of random inventories over growing finite sample spaces. The error is
measured in mean absolute value, so using it to control the mean requires
no exchange of a pointwise limit with an integral.
-/
namespace HeapBounds.Inventory
open Filter Topology Finset

noncomputable section

abbrev Sample (k : ℕ) := Ranks (2^k-1)
abbrev Count := ∀ k : ℕ, Sample k → ℝ

def avg {k : ℕ} (X : Sample k → ℝ) : ℝ :=
  (∑ s, X s) / Fintype.card (Sample k)

theorem avg_mono {k : ℕ} {X Y : Sample k → ℝ} (h : ∀ s, X s ≤ Y s) :
    avg X ≤ avg Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const {k : ℕ} (a : ℝ) : avg (fun _ : Sample k => a) = a := by
  have hp : (0:ℝ) < Fintype.card (Sample k) := by exact_mod_cast Fintype.card_pos
  simp [avg, mul_comm, hp.ne']

theorem avg_add {k : ℕ} (X Y : Sample k → ℝ) :
    avg (fun s => X s + Y s) = avg X + avg Y := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_sub {k : ℕ} (X Y : Sample k → ℝ) :
    avg (fun s => X s - Y s) = avg X - avg Y := by
  simp [avg, sum_sub_distrib, sub_div]

theorem avg_scale {k : ℕ} (a : ℝ) (X : Sample k → ℝ) :
    avg (fun s => a * X s) = a * avg X := by
  simp only [avg, ← mul_sum, mul_div_assoc]

def error (X : Count) (x : ℝ) (k : ℕ) := avg (fun s => |X k s - x|)
def Tracks (X : Count) (x : ℝ) : Prop := Tendsto (error X x) atTop (𝓝 0)

theorem error_nonneg (X : Count) (x : ℝ) (k : ℕ) : 0 ≤ error X x k := by
  unfold error avg
  positivity

theorem by_bound {X : Count} {x : ℝ} {b : ℕ → ℝ}
    (h : ∀ᶠ k in atTop, error X x k ≤ b k) (hb : Tendsto b atTop (𝓝 0)) :
    Tracks X x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hb (Eventually.of_forall (error_nonneg _ _)) h

theorem Tracks.mean {X : Count} {x : ℝ} (h : Tracks X x) :
    Tendsto (fun k => avg (X k)) atTop (𝓝 x) := by
  have hh : ∀ k, |avg (X k) - x| ≤ error X x k := by
    intro k
    have v : avg (fun s => X k s - x) = avg (X k) - x := by rw [avg_sub,avg_const]
    rw [← v]
    unfold error avg
    simp only [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  have lo : Tendsto (fun k => x - error X x k) atTop (𝓝 x) := by
    simpa using (Tendsto.const_sub x h)
  have hi : Tendsto (fun k => x + error X x k) atTop (𝓝 x) := by
    simpa using (Tendsto.const_add x h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro k
    linarith [(abs_le.mp (hh k)).1]
  · intro k
    linarith [(abs_le.mp (hh k)).2]

theorem tracks_const (c : ℝ) : Tracks (fun _ _ => c) c := by
  unfold Tracks
  have hz : error (fun _ _ => c) c = (fun _ => 0) := by funext k; simp [error,avg]
  rw [hz]
  exact tendsto_const_nhds

theorem Tracks.combine {X Y Z : Count} {x y z a b : ℝ}
    (hx : Tracks X x) (hy : Tracks Y y)
    (eq : ∀ k s, |Z k s - z| ≤ a*|X k s-x| + b*|Y k s-y|) :
    Tracks Z z := by
  apply by_bound (b := fun k => a * error X x k + b * error Y y k)
  · apply Eventually.of_forall
    intro k
    unfold error
    rw [← avg_scale,← avg_scale,← avg_add]
    exact avg_mono (eq k)
  · simpa using (Tendsto.const_mul a hx).add (Tendsto.const_mul b hy)

theorem Tracks.add {X Y : Count} {x y : ℝ} (hx : Tracks X x) (hy : Tracks Y y) :
    Tracks (fun k s => X k s + Y k s) (x+y) := by
  apply hx.combine (a := 1) (b := 1) hy
  intro k s
  simp only [one_mul]
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem Tracks.sub {X Y : Count} {x y : ℝ} (hx : Tracks X x) (hy : Tracks Y y) :
    Tracks (fun k s => X k s - Y k s) (x-y) := by
  apply hx.combine (a := 1) (b := 1) hy
  intro k s
  simp only [one_mul]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem Tracks.scale {X : Count} {x : ℝ} (a : ℝ) (hx : Tracks X x) :
    Tracks (fun k s => a * X k s) (a*x) := by
  apply hx.combine (a := |a|) (b := 0) hx
  intros
  simp [← mul_sub,abs_mul]
theorem Tracks.minimum {X Y : Count} {x y : ℝ} (hx : Tracks X x) (hy : Tracks Y y) :
    Tracks (fun k s => min (X k s) (Y k s)) (min x y) := by
  apply hx.combine (a := 1) (b := 1) hy
  intro k s
  simp only [one_mul]
  have ax := le_abs_self (X k s-x)
  have bx := neg_le_abs (X k s-x)
  have ay := le_abs_self (Y k s-y)
  have by' := neg_le_abs (Y k s-y)
  rw [abs_le]
  rcases le_total (X k s) (Y k s) with a|a <;>
    rcases le_total x y with b|b
  · rw [min_eq_left a, min_eq_left b]; constructor <;> linarith
  · rw [min_eq_left a, min_eq_right b]; constructor <;> linarith
  · rw [min_eq_right a, min_eq_left b]; constructor <;> linarith
  · rw [min_eq_right a, min_eq_right b]; constructor <;> linarith

theorem Tracks.mul {X Y : Count} {x y A : ℝ} (hx : Tracks X x) (hy : Tracks Y y)
    (hA : ∀ k s, |X k s| ≤ A) : Tracks (fun k s => X k s * Y k s) (x*y) := by
  apply hx.combine (a := |y|) (b := A) hy
  intro k s
  rw [show X k s * Y k s - x*y = y*(X k s-x)+X k s*(Y k s-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hA _ _) (abs_nonneg _))

theorem Tracks.perturb {X Y : Count} {x : ℝ} (hx : Tracks X x)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ s, |Y k s-X k s| ≤ d k) : Tracks Y x := by
  apply by_bound (b := fun k => d k + error X x k)
  · filter_upwards [h] with k hk
    unfold error
    rw [← avg_const (k := k) (d k),← avg_add]
    apply avg_mono
    intro s
    exact (abs_sub_le _ (X k s) _).trans (add_le_add (hk s) le_rfl)
  · simpa using hd.add hx

end
end HeapBounds.Inventory
