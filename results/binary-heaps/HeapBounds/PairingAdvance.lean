import HeapBounds.PairingStage

/-! Only the 63-key boundary has an additional Z class. The two
remaining cuts take a proportional sample of the entire left class.
The per-label update may include a bounded rounding error. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Transition
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p} (o : OrderLaw a)
variable [Fintype a.S] [LinearOrder a.S]

namespace Stage
variable {o} {P : Plan a.S} {X Y L W : Concrete.Dist a.S} {m l w : ℝ}
variable [Fintype a.Next] [LinearOrder a.Next]
structure Output (o : OrderLaw a) (P : Plan a.S) (Q : Plan a.Next) (q : a.S → Bool) where
  none : ∀ i k s, Q.extra i k s = 0
  left : ∀ i, Update (norm (Q.left i))
    (join (o:=o) P.active (Transition.left a (o.output (point i))))
  right : ∀ i, Update (norm (Q.right i))
    (join (o:=o) P.keep (Transition.right a (o.output (point i))))
  kept : ∀ i, Update (norm (Q.keep i))
    (join (o:=o) P.keep (Transition.split a q true
      (fun x y => o.output (point i) (a.unknown x y))))

variable (h : Stage o P X Y L W m l w) {Q : Plan a.Next} {q : a.S → Bool}
    (z : Output o P Q q)

include h z

theorem inputs (hq : o.Invariant q) (hn : 1 < n)
    (high : (a.machine o.empty).Highest W n q)
    {x y v' : ℝ}
    (ex : l/2 * loose (n:=n) = x) (ey : w/2 * top (n:=n) = y)
    (ev : w/2 * loose (n:=n) * (1-1/n) = v') (d : 0 < y) (s : y < x) (u : 0 < v') :
    Q.Inputs ((a.leftPool o.empty L).map o.up.normal) ((directed a W).map o.up.normal)
      ((a.leftPool o.empty L).map o.up.normal) ((a.continuing o.empty W q).map o.up.normal)
      x y 0 v' where
  left i := by rw [← ex]; exact .step (h.grown _) (z.left i)
  right i := by rw [← ey]; exact .step (h.saved _) (z.right i)
  extra i := by
    rw [zero_mul]
    convert Forecast.const 0 using 1
    funext k t
    simp [norm,units,z.none]
  keep i := by rw [← ev]; exact .step (h.kept hq hn high _) (z.kept i)
  supply := s
  demand := d
  more := le_rfl
  flow := u

theorem advance (hq : o.Invariant q) (hn : 1 < n)
    (high : (a.machine o.empty).Highest W n q)
    {x y v' : ℝ}
    (ex : l/2 * loose (n:=n) = x) (ey : w/2 * top (n:=n) = y)
    (ev : w/2 * loose (n:=n) * (1-1/n) = v') (d : 0 < y) (s : y < x) (u : 0 < v') :
    @Stage _ _ _ _ (a.upper o.empty) (inferInstance : Fintype a.Next)
      (inferInstance : LinearOrder a.Next) o.up Q (a.leftPool o.empty L) (directed a W)
      (a.leftPool o.empty L) (a.continuing o.empty W q)
      y (x-y) v' := by
  have z' := h.inputs z hq hn high ex ey ev d s u
  have act := z'.active (H:=(a.leftPool o.empty L).map o.up.normal)
    (u:=x-y) (fun f => by rw [zero_mul,add_zero])
  let : Fintype (a.upper o.empty).S := inferInstanceAs (Fintype a.Next)
  let : LinearOrder (a.upper o.empty).S := inferInstanceAs (LinearOrder a.Next)
  exact ⟨z'.first,z'.second,act,
    z'.keep,d,sub_pos.mpr s,u⟩

end Stage
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Stage.advance
