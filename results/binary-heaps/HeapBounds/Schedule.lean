import HeapBounds.Quota

/-! Inventory prediction rules. Each derivation uses only deterministic
quotas and centred fluctuations at individual layers. -/
namespace HeapBounds.Inventory
open Filter Topology Finset Pricing
noncomputable section

inductive Forecast : Count → ℝ → Prop where
  | const (c : ℝ) : Forecast (fun _ _ => c) c
  | add {X Y x y} : Forecast X x → Forecast Y y →
      Forecast (fun k s => X k s + Y k s) (x+y)
  | sub {X Y x y} : Forecast X x → Forecast Y y →
      Forecast (fun k s => X k s - Y k s) (x-y)
  | scale {X x} (a : ℝ) : Forecast X x → Forecast (fun k s => a*X k s) (a*x)
  | minimum {X Y x y} : Forecast X x → Forecast Y y → x ≠ y →
      Forecast (fun k s => min (X k s) (Y k s)) (min x y)
  | quota {X Y D x y d} : Forecast X x → Forecast Y y → Forecast D d → 0 < d →
      (∀ k s, 0 ≤ X k s ∧ X k s ≤ 1 ∧ 0 ≤ Y k s ∧ Y k s ≤ D k s) →
      Forecast (fun k s => X k s * Y k s / D k s) (x*y/d)
  | round {X x} : Forecast X x → (∀ k s, 0 ≤ X k s) →
      Forecast (fun k s => down k (X k s)) x
  | step {X Y x} : Forecast X x → Update Y X → Forecast Y x

theorem Forecast.tracks {X x} (h : Forecast X x) : Tracks X x := by
  induction h with
  | const c => exact tracks_const c
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | scale c _ a => exact a.scale c
  | minimum _ _ _ a b => exact a.minimum b
  | quota _ _ _ p h a b c => exact a.product_quota b c p h
  | round _ h a => exact a.down h
  | step _ u a => exact u.tracks a

structure Pools where
  X : Count
  Y : Count
  Z : Count
  T : Count
  left7 : Count
  left8 : Count
  right7 : Count
  right8 : Count
  pool6 : Count
  pool7 : Count

def Pools.take6 (P : Pools) : Count := fun k s => min (P.X k s) (P.Y k s)
def Pools.take7 (P : Pools) : Count := fun k s => min (P.left7 k s) (P.right7 k s)
def Pools.take8 (P : Pools) : Count := fun k s => min (P.left8 k s) (P.right8 k s)
def Pools.pool5 (P : Pools) : Count := fun k s => P.T k s - P.X k s - P.Z k s

structure Rules (P : Pools) where
  fx : Forecast P.X x
  fy : Forecast P.Y y
  fz : Forecast P.Z z
  ft : Forecast P.T t
  l7 : Update P.left7 (fun k s => (126/127)*(P.X k s - P.take6 k s + P.Z k s))
  r7 : Update P.right7 (fun k s => (1/127)*P.pool5 k s)
  l8 : Update P.left8 (fun k s => (254/255)*(P.left7 k s - P.take7 k s))
  r8 : Update P.right8 (fun k s => (1/255)*P.pool6 k s)
  w6step : Update P.pool6 (fun k s => (126/127*(62/63))*P.pool5 k s)
  w7step : Update P.pool7 (fun k s => (254/255*(126/127))*P.pool6 k s)

theorem Rules.forecasts {P : Pools} (R : Rules P) :
    Forecast P.take6 y ∧ Forecast P.take7 q7 ∧ Forecast P.take8 q8 ∧
    Forecast P.pool5 v ∧ Forecast P.pool6 w6 ∧ Forecast P.pool7 w7 := by
  have h6 : Forecast P.take6 y := by
    have hh := R.fx.minimum R.fy supply.2.1.ne'
    rw [min_eq_right supply.2.1.le] at hh
    unfold Pools.take6
    exact hh
  have h5 : Forecast P.pool5 v := (R.ft.sub R.fx).sub R.fz
  have h6w : Forecast P.pool6 w6 := by
    unfold w6
    rw [show v * (126/127) * (62/63) = (126/127*(62/63))*v by ring]
    exact .step (.scale _ h5) R.w6step
  have h7w : Forecast P.pool7 w7 := by
    unfold w7
    rw [show w6 * (254/255) * (126/127) = (254/255*(126/127))*w6 by ring]
    exact .step (.scale _ h6w) R.w7step
  have l : Forecast P.left7 (u*(126/127)) := by
    rw [mul_comm]
    exact .step (.scale _ ((R.fx.sub h6).add R.fz)) R.l7
  have r : Forecast P.right7 q7 := by
    rw [show q7 = (1/127) * v by unfold q7; ring]
    exact .step (.scale _ h5) R.r7
  have h7 : Forecast P.take7 q7 := by
    have hh := l.minimum r supply.2.2.2.2.2.1.ne'
    rw [min_eq_right supply.2.2.2.2.2.1.le] at hh
    unfold Pools.take7
    exact hh
  have l' : Forecast P.left8 ((u*(126/127)-q7)*(254/255)) := by
    rw [mul_comm]
    exact .step (.scale _ (l.sub h7)) R.l8
  have r' : Forecast P.right8 q8 := by
    rw [show q8 = (1/255) * w6 by unfold q8; ring]
    exact .step (.scale _ h6w) R.r8
  have h8 : Forecast P.take8 q8 := by
    have hh := l'.minimum r' supply.2.2.2.2.2.2.ne'
    rw [min_eq_right supply.2.2.2.2.2.2.le] at hh
    unfold Pools.take8
    exact hh
  exact ⟨h6,h7,h8,h5,h6w,h7w⟩

end
end HeapBounds.Inventory
