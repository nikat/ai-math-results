import HeapBounds.Schedule

/-!
Finite populations can be replaced by their predictions against any
uniformly bounded family of prices. Neither the random populations nor
the prices are required to be independent across classes.
-/
namespace HeapBounds.Inventory
open Filter Topology Finset
noncomputable section

theorem vanishing_product {a b : ℕ → ℝ} {B : ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : ∀ k, |b k| ≤ B) : Tendsto (fun k => a k * b k) atTop (𝓝 0) := by
  have hab : Tendsto (fun k => |a k| * B) atTop (𝓝 0) := by
    simpa using ha.abs.mul_const B
  have h : ∀ k, |a k*b k| ≤ |a k| * B := fun k => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun k => -(|a k| * B)) atTop (𝓝 0) by simpa using hab.neg) hab
  · exact fun k => (abs_le.mp (h k)).1
  · exact fun k => (abs_le.mp (h k)).2

theorem Forecast.priced {A : Count} {a : ℝ} (h : Forecast A a)
    {f : ℕ → ℝ} {B : ℝ} (hf : ∀ k, |f k| ≤ B) :
    Tendsto (fun k => (avg (A k) - a)*f k) atTop (𝓝 0) := by
  apply vanishing_product _ hf
  simpa using h.tracks.mean.sub_const a

theorem finite_zero {n : ℕ} (f : Fin n → ℕ → ℝ)
    (h : ∀ i, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i, f i k) atTop (𝓝 0) := by
  suffices ∀ t : Finset (Fin n), Tendsto (fun k => ∑ i ∈ t, f i k) atTop (𝓝 0) from
    this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    simpa using (h a).add ih

/-- The two equations refer to the same fixed-height prices. Common terms
(for example the upper-only navigation charge) cancel exactly. The first
coefficient is the size of the eligible pool. The remaining terms may price
the displayed word marginals separately, including signed mixtures. -/
structure Mix (actual ideal : ℕ → ℝ) (pool : Count) (mass : ℝ) where
  classes : ℕ
  freq : Fin classes → Count
  weight : Fin classes → ℝ
  predicted : ∀ i, Forecast (freq i) (weight i)
  common : ℕ → ℝ
  main : ℕ → ℝ
  price : Fin classes → ℕ → ℝ
  cap : ℝ
  single : ∀ k, |main k| ≤ cap
  bounded : ∀ i k, |price i k| ≤ cap
  finite : ∀ᶠ k in atTop, actual k =
    common k + avg (pool k)*main k + ∑ i, avg (freq i k)*price i k
  fixed : ∀ᶠ k in atTop, ideal (k-1) =
    common k + mass*main k + ∑ i, weight i*price i k

theorem Mix.limit {actual ideal pool mass} (m : Mix actual ideal pool mass)
    (hp : Forecast pool mass) {r : ℝ} (h : Tendsto ideal atTop (𝓝 r)) :
    Tendsto actual atTop (𝓝 r) := by
  have off : Tendsto (fun k : ℕ => k-1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    omega
  have other := finite_zero
    (fun i k => (avg (m.freq i k) - m.weight i)*m.price i k)
    (fun i => (m.predicted i).priced (m.bounded i))
  have z := (h.comp off).add ((hp.priced m.single).add other)
  simp only [add_zero,Function.comp_def] at z
  apply z.congr'
  filter_upwards [m.finite,m.fixed] with k hf hi
  rw [hf, hi]
  simp only [sub_mul,sum_sub_distrib]
  ring

end
end HeapBounds.Inventory
