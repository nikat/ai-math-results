import HeapBounds.PairingSplit

/-! Transfer a normalized input law through a whole layer. Counts
are measured per 32 input positions, so ordinary pairs contribute
half the input mass. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Transition
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p} (o : OrderLaw a)
variable [Fintype a.S] [LinearOrder a.S]

structure Stage (o : OrderLaw a) (P : Plan a.S)
    (X Y L W : Concrete.Dist a.S) (m l w : ℝ) : Prop where
  gx : Law P.first (X.map o.normal) m
  gy : Law P.second (Y.map o.normal) m
  active : Law P.active (L.map o.normal) l
  keep : Law P.keep (W.map o.normal) w
  pos : 0 < m
  left : 0 < l
  cont : 0 < w

namespace Stage
variable {o} {P : Plan a.S} {X Y L W : Concrete.Dist a.S} {m l w : ℝ}
    (h : Stage o P X Y L W m l w)

def join (A : Batch a.S) (f : a.Next → ℝ) : Count :=
  fun k s => (1/2) * charge true A A (fun x y => vacancy a o.empty x y f) k s

theorem transfer {D : Concrete.Dist a.S} {A : Batch a.S} {t : ℝ}
    (hA : Law A (D.map o.normal) t) (ht : 0 < t) (hb : ∀ k s, total A k s ≤ 2^k/32)
    (f : a.Next → ℝ) (eq : ∀ x y, vacancy a o.empty (o.normal x) (o.normal y) f =
      vacancy a o.empty x y f) :
    Forecast (join (o:=o) A f) (t/2 * Transition.law a o.empty D f) := by
  have e := (hA.product hA ht hb true (fun x y => vacancy a o.empty x y f)).scale (1/2)
  convert e using 1
  · rfl
  change t / 2 * Transition.law a o.empty D f = 1/2 *
    (t * D.eval (fun x => D.eval (fun y => vacancy a o.empty (o.normal x) (o.normal y) f)))
  simp only [eq,Transition.law]
  ring

include h
theorem grown (f : a.Next → ℝ) :
    Forecast (join (o:=o) P.active (Transition.left a (o.output f)))
      (l/2 * loose (n:=n) * ((a.leftPool o.empty L).map o.up.normal).eval f) := by
  have t := transfer h.active h.left (fun k s => (P.bounds k s).2.1)
    (Transition.left a (o.output f)) (o.left (f:=f))
  rw [left_eq,← mul_assoc] at t
  exact t

theorem saved (f : a.Next → ℝ) :
    Forecast (join (o:=o) P.keep (Transition.right a (o.output f)))
      (w/2 * top (n:=n) * ((directed a W).map o.up.normal).eval f) := by
  have t := transfer h.keep h.cont (fun k s => (P.bounds k s).2.2)
    (Transition.right a (o.output f)) (o.right (f:=f))
  rw [right_eq,← mul_assoc] at t
  exact t

theorem kept {q : a.S → Bool} (hq : o.Invariant q) (hn : 1 < n)
    (high : (a.machine o.empty).Highest W n q) (f : a.Next → ℝ) :
    Forecast (join (o:=o) P.keep (Transition.split a q true
      (fun x y => o.output f (a.unknown x y))))
      (w/2 * loose (n:=n) * (1-1/n) * ((a.continuing o.empty W q).map o.up.normal).eval f) := by
  have t := transfer h.keep h.cont (fun k s => (P.bounds k s).2.2)
    _ (o.split_eq hq (o.propagated f) true)
  rw [continue_eq a o.empty W q hn high,← mul_assoc,← mul_assoc] at t
  exact t

theorem chosen {q : a.S → Bool} (hq : o.Invariant q)
    (high : (a.machine o.empty).Highest W n q) {f : a.S → a.S → ℝ} (hf : o.both f) :
    Forecast (join (o:=o) P.keep (Transition.split a q false f))
      (w/2 * loose (n:=n) / n *
        ((a.machine o.empty).following W .H).eval (fun x => W.eval (f x))) := by
  have t := transfer h.keep h.cont (fun k s => (P.bounds k s).2.2)
    _ (o.split_eq hq hf false)
  rw [reserve a o.empty W q high] at t
  convert t using 1
  ring

end Stage
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Stage.kept
#print axioms HeapBounds.Inventory.Pairing.Stage.chosen
