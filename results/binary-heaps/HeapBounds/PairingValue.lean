import HeapBounds.PairingAccept

/-! Predictable bills for a layer in units of one original input
position. The factor one half in the formation is the left win. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}
open Upper Upper.Wake Exposure Lower Finset
namespace Value
variable {l : Upper.Layout a} (D : Turn l) (o : OrderLaw a)
  [Fintype a.S] [LinearOrder a.S] (P : Plan a.S) (q : a.S → Bool)
  (b : a.Pair → Bool)

def gate (f : a.Pair → ℝ) : Count :=
  fun k s => (1/64) * charge false P.first P.second (D.extra (fun _ => true) f) k s

def flag (f : a.Pair → ℝ) : Count :=
  fun k s => (1/32) * Stage.join (o:=o) P.keep
    (Transition.split a q false (D.reward b f)) k s

variable {o P D q b} {X Y L W : Concrete.Dist a.S} {m u w : ℝ} {U V : Concrete.Dist a.Known}
    (h : Stage o P X Y L W m u w) (hd : Compatible D o)
include h hd

theorem formation (hu : Opens D X U) (hv : Known (a:=a) Y V) {f : a.Pair → ℝ}
    (hf : PairTest o f) : Forecast (gate D P f) (m/64 * (U.prod V).eval f) := by
  have r := h.gx.product h.gy h.pos
    (by rw [P.size_first]; exact fun k s => (P.bounds k s).1)
    false (D.extra (fun _ => true) f)
  have t : (X.map o.normal).eval
      (fun x => (Y.map o.normal).eval (D.extra (fun _ => true) f x)) =
      (U.prod V).eval f := by
    have g := Exposure.extra hu hv (fun _ => true) f
    simp only [Dist.indicator,ite_true,one_mul] at g
    rw [← g]
    apply congrArg X.eval
    funext x
    apply congrArg Y.eval
    funext y
    exact (stable_extra hd (unrestricted o) hf (o.norm x) (o.norm y)).symm
  rw [t] at r
  convert r.scale (1/64) using 1
  · rfl
  · ring

theorem reservation (hu : Opens D W U) (hv : Known (a:=a) ((a.machine o.empty).following W .H) V)
    (vac : Vacant (a:=a) W) (qi : o.Invariant q) (high : (a.machine o.empty).Highest W n q)
    (hb : FilterTest o b) {f : a.Pair → ℝ} (hf : PairTest o f) :
    Forecast (flag D o P q b f)
      (w/2 * Transition.loose (n:=n) / n / 64 *
        (U.prod V).eval (fun i => Dist.indicator b i * f i)) := by
  have r := h.chosen qi high (stable_reward hd hb hf)
  rw [Exposure.reward hu hv vac] at r
  convert r.scale (1/32) using 1
  · rfl
  · ring

end Value
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Value.formation
#print axioms HeapBounds.Inventory.Pairing.Value.reservation
