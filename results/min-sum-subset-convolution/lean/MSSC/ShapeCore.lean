import MSSC.ShapeInit

/-! The entire preparation of one key uses a single reusable input. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota Covering.Tier

variable {n H W a b c d : Nat} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits) (g : Index n)

def command := Cmd.seq beginKey pair

def keyPrice (L n : Nat) := 61*n+106*L+98

theorem fixed_keep (h : Fixed s u m d) (lo : 135*2^n ≤ d)
    (same : ∀ j, j = 49 ∨ d ≤ j ∧ j < base s d ∧ j ≠ d+2 → t j = m j) :
    Fixed s u t d := by
  have pos := Nat.two_pow_pos n
  rw [base_eq] at same
  refine ⟨(same _ (by omega)).trans h.ptr,(same _ (by omega)).trans h.maskVal,
    (same _ (by omega)).trans h.num,h.first.change ?_,h.second.change ?_⟩
  · intro j hj top
    rw [span_tp] at top
    unfold srcA at hj top
    exact same _ (by omega)
  · intro j hj top
    rw [span_jp] at top
    unfold srcC srcA at hj top
    exact same _ (by omega)

theorem command_eval (h : Fixed s u m d)
    (dim : m 0 = n) (r : m 41 = ↑(133*2^n : Nat)) (l : m 40 = ↑(132*2^n : Nat))
    (key : m 43 = g.val) (bits : 2*n+7 ≤ W) (lo : 135*2^n ≤ d)
    (last : Addr H W (s.raw (base s d))) :
    ∃ t k, k ≤ keyPrice s.B.length n ∧ Eval H W command m t k ∧
      s.Source u g t (base s d) ∧ QuotaK.Frame (base s d) (s.labelsAt (base s d)) m t := by
  obtain ⟨v,init,params,keep⟩ := beginKey_eval s u g h dim r l key bits lo last
  have pos := Nat.two_pow_pos n
  have fixed := fixed_keep s u h (t:=v) lo (fun j hj =>
    keep _ (by unfold QuotaK.retained; omega))
  obtain ⟨t,k,time,run,out,fr⟩ :=
    pair_eval s u g params fixed.first fixed.second bits (by unfold srcA; omega)
      (by rw [span_tp]; exact Nat.le_refl _) (by rw [span_jp]; exact Nat.le_refl _)
      (by rw [base_eq]; omega) (last.down (by unfold Plan.raw; omega))
  refine ⟨_,_,?_,init.seq run,out,fun j hj away => (fr j hj away).trans (keep j hj)⟩
  unfold pairCost sideCost at time
  unfold keyPrice
  omega

end MSSC.RAM.Flow.ShapeK
