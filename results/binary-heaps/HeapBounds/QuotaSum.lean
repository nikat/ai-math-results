import HeapBounds.Frontier

/-!
# Convolution of residual score quotas

The two histograms carry their original masses. Pairing therefore
divides each product by one copy of the residual mass. Clipping the
finite predictions makes the product rule applicable on all samples,
including those with empty residual pools.
-/
namespace HeapBounds.Inventory.Lower.ThirtyOne.Score
open Finset
noncomputable section

def conv (A B : ℕ → ℝ) (D : ℝ) (i : ℕ) : ℝ :=
  (62/63 : ℝ) * ∑ j ∈ range (i+1), A j * B (i-j) / D

def upto (A B : ℕ → ℝ) (D : ℝ) : ℝ :=
  ∑ i ∈ range 9, conv A B D i

def capped (A : ℕ → ℝ) (d : ℝ) : ℕ → ℝ :=
  fun j => min (max (A j) 0) d

def convCount (X Y : ℕ → Count) (Z : Count) (i : ℕ) : Count := fun k s =>
  let d := max (Z k s) 0
  conv (capped (fun j => X j k s) 1) (capped (fun j => Y j k s) d) d i

def uptoCount (X Y : ℕ → Count) (Z : Count) : Count :=
  fun k s => ∑ i ∈ range 9, convCount X Y Z i k s

private theorem forecastPositive {X : Count} {x : ℝ} (h : Forecast X x) (hp : 0 < x) :
    Forecast (fun k s => max (X k s) 0) (max x 0) := by
  have e (a : ℝ) : a - min a 0 = max a 0 := by
    rcases le_total a 0 with ha|ha
    · rw [min_eq_left ha,max_eq_right ha,sub_self]
    · rw [min_eq_right ha,max_eq_left ha,sub_zero]
  simpa only [e] using h.sub (h.minimum (.const 0) hp.ne')

private theorem forecastRange {X : ℕ → Count} {A : ℕ → ℝ}
    (n : ℕ) (h : ∀ j < n, Forecast (X j) (A j)) :
    Forecast (fun k s => ∑ j ∈ range n, X j k s) (∑ j ∈ range n, A j) := by
  induction n with
  | zero => simpa using Forecast.const 0
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

variable {X Y : ℕ → Count} {Z : Count} {A B : ℕ → ℝ} {d : ℝ}

theorem forecastConv (hX : ∀ j, Forecast (X j) (A j)) (hY : ∀ j, Forecast (Y j) (B j))
    (hZ : Forecast Z d) (hd : 0 < d) (i : ℕ)
    (hA : ∀ j ≤ i, 0 ≤ A j ∧ A j < 1) (hB : ∀ j ≤ i, 0 < B j ∧ B j < d)
    (nn : ∀ j k s, 0 ≤ X j k s) :
    Forecast (convCount X Y Z i) (conv (capped A 1) (capped B d) d i) := by
  have z : Forecast (fun k s => max (Z k s) 0) d := by
    simpa only [max_eq_left hd.le] using forecastPositive hZ hd
  let U : ℕ → Count := fun j k s => min (max (X j k s) 0) 1
  let V : ℕ → Count := fun j k s => min (max (Y j k s) 0) (max (Z k s) 0)
  let Q : ℕ → Count := fun j k s => U j k s * V (i-j) k s / max (Z k s) 0
  let q := fun j => capped A 1 j * capped B d (i-j) / d
  have term (j : ℕ) (hj : j < i+1) : Forecast (Q j) (q j) := by
    obtain ⟨a,b⟩ := hA j (by omega)
    obtain ⟨c,e⟩ := hB (i-j) (Nat.sub_le _ _)
    have u : Forecast (U j) (capped A 1 j) := by
      simpa only [U,capped,max_eq_left a,max_eq_left (nn j _ _)] using
        (hX j).minimum (.const 1) b.ne
    have v : Forecast (V (i-j)) (capped B d (i-j)) :=
      (forecastPositive (hY (i-j)) c).minimum z (by rw [max_eq_left c.le]; exact e.ne)
    refine u.quota v z hd ?_
    intro k s
    exact ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _,
      le_min (le_max_right _ _) (le_max_right _ _),min_le_right _ _⟩
  exact (forecastRange (i+1) term).scale (62/63)

theorem forecastUpto (hX : ∀ j, Forecast (X j) (A j)) (hY : ∀ j, Forecast (Y j) (B j))
    (hZ : Forecast Z d) (hd : 0 < d)
    (hA : ∀ j ≤ 8, 0 ≤ A j ∧ A j < 1) (hB : ∀ j ≤ 8, 0 < B j ∧ B j < d)
    (nn : ∀ j k s, 0 ≤ X j k s) :
    Forecast (uptoCount X Y Z) (upto (capped A 1) (capped B d) d) :=
  forecastRange 9 fun i hi => forecastConv hX hY hZ hd i
    (fun j hj => hA j (by omega)) (fun j hj => hB j (by omega)) nn


/-- Only entries through i are involved in the i-th coefficient. -/
theorem conv_capped (i : ℕ) (hA : ∀ j ≤ i, 0 ≤ A j ∧ A j ≤ 1)
    (hB : ∀ j ≤ i, 0 ≤ B j ∧ B j ≤ d) :
    conv (capped A 1) (capped B d) d i = conv A B d i := by
  unfold conv
  congr 1
  apply sum_congr rfl
  intro j hj
  obtain ⟨a,b⟩ := hA j (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨c,e⟩ := hB (i-j) (Nat.sub_le _ _)
  simp only [capped,max_eq_left a,min_eq_left b,max_eq_left c,min_eq_left e]

theorem upto_capped (hA : ∀ j ≤ 8, 0 ≤ A j ∧ A j ≤ 1)
    (hB : ∀ j ≤ 8, 0 ≤ B j ∧ B j ≤ d) :
    upto (capped A 1) (capped B d) d = upto A B d := by
  apply sum_congr rfl
  intro i hi
  have h : i ≤ 8 := Nat.le_of_lt_succ (mem_range.mp hi)
  exact conv_capped i (fun j hj => hA j (hj.trans h)) (fun j hj => hB j (hj.trans h))

theorem forecastConv_exact (hX : ∀ j, Forecast (X j) (A j))
    (hY : ∀ j, Forecast (Y j) (B j)) (hZ : Forecast Z d) (hd : 0 < d) (i : ℕ)
    (hA : ∀ j ≤ i, 0 ≤ A j ∧ A j < 1) (hB : ∀ j ≤ i, 0 < B j ∧ B j < d)
    (nn : ∀ j k s, 0 ≤ X j k s) :
    Forecast (convCount X Y Z i) (conv A B d i) := by
  rw [← conv_capped i (fun j hj => ⟨(hA j hj).1,(hA j hj).2.le⟩)
    (fun j hj => ⟨(hB j hj).1.le,(hB j hj).2.le⟩)]
  exact forecastConv hX hY hZ hd i hA hB nn

theorem forecastUpto_exact (hX : ∀ j, Forecast (X j) (A j))
    (hY : ∀ j, Forecast (Y j) (B j)) (hZ : Forecast Z d) (hd : 0 < d)
    (hA : ∀ j ≤ 8, 0 ≤ A j ∧ A j < 1) (hB : ∀ j ≤ 8, 0 < B j ∧ B j < d)
    (nn : ∀ j k s, 0 ≤ X j k s) :
    Forecast (uptoCount X Y Z) (upto A B d) := by
  rw [← upto_capped (fun j hj => ⟨(hA j hj).1,(hA j hj).2.le⟩)
    (fun j hj => ⟨(hB j hj).1.le,(hB j hj).2.le⟩)]
  exact forecastUpto hX hY hZ hd hA hB nn

end
end HeapBounds.Inventory.Lower.ThirtyOne.Score

#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.forecastConv
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.forecastUpto
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.forecastConv_exact
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.forecastUpto_exact

