import MSSC.ShapeBuild
import MSSC.ShapeCache
import MSSC.TierRun

/-! Both descriptions use the same bounded scratch space. The first
result is cached while the second input is read. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota Covering.Tier

variable {n H W a b c d : Nat} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits) (g : Index n)

def sideCost (L n : Nat) := 23*n + 53*L + 22

theorem tp_length : s.tp.length = s.B.length := by rw [Plan.tp,slices,parts_length]

theorem jp_length : s.jp.length = s.B.length := by rw [Plan.jp,slices,parts_length]

def pair := Cmd.seq (.seq (build true) cache) (.seq retarget (.seq (build false) restore))

structure Params (m : Mem) (a c b : Nat) : Prop where
  left : Setup m a b s.B.length (mask (leftFree s.D u g)) (leftB s.D u g) (leftA s.D u g) false
  raw : m 28 = s.raw b
  labels : m 30 = s.labelsAt b
  src : m 33 = c
  dst : m 34 = s.next b
  len : m 35 = s.B.length
  free : m 36 = (mask (rightFree s.D u g)).val
  base : m 37 = (rightA s.D u g).val
  extra : m 38 = (rightTop s.D u g).val
  flag : m 39 = if decide ((leftA s.D u g).val ≠ 0) then 1 else 0
  save : m 47 = b

def outside (j : Nat) := j < 2 ∨ j = 8 ∨ j = 9 ∨ 27 < j ∧ j ≠ 44 ∧ j ≠ 45 ∧ j ≠ 48

instance (j : Nat) : Decidable (outside j) := by unfold outside; infer_instance

theorem first_eval (h : Params s u g m a c b)
    (src : Source m a s.testQuota s.tp) (bits : 2*n+7 ≤ W) (lo : 80 ≤ a)
    (sep : a+span s.tp ≤ b) (large : 2^n ≤ b) (far : Addr H W (s.next b)) :
    ∃ t l, l ≤ sideCost s.B.length n+3 ∧ Eval H W (.seq (build true) cache) m t l ∧
      t 2 = 0 ∧ t 44 = (leftA s.D u g).val ∧ t 45 = (leftB s.D u g).val ∧
      t 48 = (s.left u g).pieces.length ∧ QuotaK.Spec t b (s.left u g).pieces ∧
      (∀ j, outside j → j < b ∨ s.next b ≤ j → t j = m j) := by
  have last : s.next b = b+span s.tp+3 := by rw [Plan.next,Plan.reserve,span_tp]; omega
  have inL := h.left
  rw [← tp_length] at inL
  have big := Nat.lt_two_pow_self (n:=n)
  obtain ⟨v,l,time,ev,z,len,tape,keep⟩ :=
    build_eval true inL src (fits_tp s) bits lo sep (by omega) (last ▸ far)
  rw [desc_left] at len tape
  have ct : v 26 = (s.left u g).pieces.length := by rw [QuotaK.Desc.pieces,List.length_map,len]
  have A := (keep 6 (by decide) (by decide) (by decide) (by omega)).trans h.left.extra
  have B := (keep 5 (by decide) (by decide) (by decide) (by omega)).trans h.left.base
  have lim := s.left_span u g
  unfold QuotaK.Desc.span QuotaK.cells at lim
  have low (i : Index n) := far.down (j:=i.val) (by have := i.isLt; omega)
  obtain ⟨t,go,x,y,count,save⟩ := cache_eval z A B ct (far.down (by omega)) (low _) (low _)
    (far.down (by rw [Plan.next,Plan.reserve]; omega))
  refine ⟨_,_,?_,ev.seq go,(save 2 (by decide) (by decide) (by decide)).trans z,
    x,y,count,QuotaK.Spec.change tape ?_,?_⟩
  · have len := span_tp s
    unfold span at len
    unfold work at time
    rw [tp_length] at time len
    unfold sideCost
    omega
  · intro j hj _
    exact save _ (by omega) (by omega) (by omega)
  · intro j hj away
    unfold outside at hj
    exact (save j (by omega) (by omega) (by omega)).trans
      (keep j (by unfold stable; omega) (by omega) (by omega) (by omega))

end MSSC.RAM.Flow.ShapeK
