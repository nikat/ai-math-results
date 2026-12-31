import MSSC.ShapeSides

/-! A pair of packed descriptions from position weights. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota Covering.Tier

variable {n H W a b c d : Nat} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits) (g : Index n)

def pairCost (L n : Nat) := 2*sideCost L n + 19

theorem pair_eval (h : Params s u g m a c b)
    (src : Source m a s.testQuota s.tp) (snd : Source m c (fun _ => 0) s.jp)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (sep : a+span s.tp ≤ c)
    (mid : c+span s.jp ≤ b) (large : 2^n ≤ b) (far : Addr H W (s.labelsAt b)) :
    ∃ t l, l ≤ pairCost s.B.length n ∧ Eval H W pair m t l ∧
      s.Source u g t b ∧ QuotaK.Frame b (s.labelsAt b) m t := by
  have B : s.next b = b+span s.tp+3 := by rw [Plan.next,Plan.reserve,span_tp]; omega
  have E : s.labelsAt b = s.next b+span s.jp+3 := by
    rw [Plan.labelsAt,Plan.reserve,span_jp]; omega
  have L : s.B.length ≤ b := by rw [span_jp] at mid; omega
  have reg := far.down (j:=79) (by omega)
  have sm (i : Index n) := far.down (j:=i.val) (by have := i.isLt; omega)
  obtain ⟨v,l,time,ev,z,A,K,count,tape,keep⟩ :=
    first_eval s u g h src bits lo (by omega) large (far.down (by omega))
  have small (j : Nat) (hj : outside j) (low : j < 80) := keep j hj (by omega)
  obtain ⟨w,go,src',dst',size',free',base',extra',flag',save⟩ :=
    retarget_eval z ((small _ (by decide) (by decide)).trans h.src)
      ((small _ (by decide) (by decide)).trans h.dst)
      ((small _ (by decide) (by decide)).trans h.len)
      ((small _ (by decide) (by decide)).trans h.free)
      ((small _ (by decide) (by decide)).trans h.base)
      ((small _ (by decide) (by decide)).trans h.extra)
      ((small _ (by decide) (by decide)).trans h.flag)
      reg (far.down (by omega)) (far.down (by omega)) (far.down (by omega)) (sm _) (sm _) (sm _)
  have same (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ 27 < j) :=
    save j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have st : Setup w c (s.next b) s.jp.length (mask (rightFree s.D u g)) (rightA s.D u g)
      (rightTop s.D u g) (decide ((leftA s.D u g).val ≠ 0)) :=
    ⟨free',base',extra',src',flag',dst',by rw [jp_length]; exact size'⟩
  have input := snd.change (t:=w) (fun j hj top =>
    (same j (by omega)).trans (keep j (by unfold outside; omega) (by omega)))
  have big := Nat.lt_two_pow_self (n:=n)
  obtain ⟨x,r,bound,run,zero,len,output,fr⟩ :=
    build_eval false st input (fits_jp s) bits (by omega) (by omega) (by omega) (E ▸ far)
  rw [desc_right] at len output
  have R : x 26 = (s.right u g).pieces.length := by rw [QuotaK.Desc.pieces,List.length_map,len]
  have vx (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ 27 < j)
      (away : j < s.next b ∨ s.labelsAt b ≤ j) :=
    (fr j (by unfold stable; omega) (by omega) (by omega) (by omega)).trans (same j hj)
  have low (j : Nat) (hj : 27 < j ∧ j < 80) := vx j (by omega) (by omega)
  have C := (fr 5 (by decide) (by decide) (by decide) (by omega)).trans base'
  have lcap := s.left_span u g
  have rcap := s.right_span u g
  have cap : (s.left u g).span ≤ span s.tp+3 := by rw [span_tp]; omega
  unfold QuotaK.Desc.span QuotaK.cells at lcap rcap
  obtain ⟨t,done,fst,sec,thd,four,labels,leftPtr,leftLen,rightPtr,rightLen,last⟩ :=
    restore_eval zero ((low _ (by decide)).trans A) ((low _ (by decide)).trans K)
      ((low _ (by decide)).trans ((small _ (by decide) (by decide)).trans h.save))
      ((low _ (by decide)).trans count) C R
      ((low _ (by decide)).trans ((small _ (by decide) (by decide)).trans h.dst))
      ((low _ (by decide)).trans ((small _ (by decide) (by decide)).trans h.labels))
      reg (sm _) (sm _) (far.down (by omega)) (far.down (by rw [span_jp] at E; omega)) (sm _)
      (far.down (by rw [span_jp] at E; omega)) (far.down (by omega)) far
  have tx (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ j = 28 ∨ 31 < j) :=
    last j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have frame : QuotaK.Frame b (s.labelsAt b) m t := by
    intro j hj away
    unfold QuotaK.retained at hj
    exact (tx j (by omega)).trans ((vx j (by omega) (by omega)).trans
      (keep j (by unfold outside; omega) (by omega)))
  refine ⟨_,_,?_,ev.seq (go.seq (run.seq done)),⟨⟨fst,sec,labels,leftPtr,leftLen⟩,
    thd,four,rightPtr,rightLen,?_,tape.change ?_,QuotaK.Spec.change output ?_⟩,frame⟩
  · have width := span_jp s
    unfold span at width
    unfold work at bound
    rw [jp_length] at width bound
    unfold pairCost sideCost at *
    omega
  · exact (tx _ (by decide)).trans ((low _ (by decide)).trans
      ((small _ (by decide) (by decide)).trans h.raw))
  · intro j hj top
    unfold QuotaK.Desc.span at cap
    exact (tx j (by omega)).trans (vx j (by omega) (by omega))
  · intro j hj _
    exact tx j (by omega)

end MSSC.RAM.Flow.ShapeK
