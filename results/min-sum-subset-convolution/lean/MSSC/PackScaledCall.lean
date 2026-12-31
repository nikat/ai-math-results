import MSSC.PackWrap
import MSSC.PackScaleEval

/-! An integer plan for a scaled tensor gives exact answers for the
unscaled tensor with explicit time, space and register conventions. -/
namespace MSSC.RAM.Flow.BankK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK

variable {n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem}


variable (V : Nat) (xs : List (Raw a m w (m/K+1))) (ys : List (Raw b m w (m/K+1)))

def scaledCall (plan : Plan a b c K) (w u δ : Nat) :=
  NormalizeK.wrap (combined w (factors plan)) u (δ*K) (HistK.command u (combined w (factors plan)))

theorem scaled_call_eval {β δ : Nat} (hK : 0 < K) (one : T a₀ b₀ c₀ = 1)
    (ok : Tensor.Represents (scale δ T) plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    (unit : st 3 = 1) (fit : Fit W st)
    (base : st 49 = x) (power : st 29 = ↑(m/K+1 : Nat)) (len : st 46 = V)
    (start : 87 ≤ x) (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (left : HistK.Source st H W y₁ 4 5 M v ((xs.map (bundle hK a₀)).map FuseK.encode))
    (right : HistK.Source st H W y₂ 6 7 M v ((ys.map (bundle hK b₀)).map FuseK.encode))
    (sx : y₁+3*xs.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₁)
    (sy : y₂+3*ys.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e)
    (scaleBits : δ*K*(m/K+1)+(m/K+1)+2 ≤ W)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors plan)).widthConstant j u e ≤ W) :
    ∃ t steps,
      steps + 8*(needed plan w m V + block u V) ≤
        3*price plan w u j J L β m E (xs.length+ys.length) ∧
      Eval H W (scaledCall plan w u δ) st t steps ∧ Answers V xs ys plan hK c₀ pos x u A B T t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 29 = ↑(CollectK.bank plan x u V w m) ∧
      Outside x (origin x u V+8*needed plan w m V) st t := by
  let F := combined w (factors plan)
  have vol : span (a^K*2^w) (b^K*2^w) (c^K*2^w) (plan.length*2^w) (m/K+1) V =
      needed plan w m V := by rw [span,volume_pair,needed,capacity]
  have rank := Nat.mul_pos (scaled_positive one ok) (Nat.two_pow_pos w)
  obtain ⟨dim,range⟩ := FoldK.bounds (u:=u) he limit
  have small := Nat.le_trans (round_lengths hK m).1 size
  have init := size_bits F small he limit pos input bits
  unfold CollectK.bank price
  rw [←vol]
  apply NormalizeK.wrap_eval F unit fit power base len start (by rwa [vol]) pos digit rank range dim init
    (Nat.succ_pos _) scaleBits (by omega)
  intro a' keep num
  rw [vol] at keep
  have fixed (j : Nat) (hj : j ≤ 49) (ne : sizeSafe j) := keep j ne (.inl (by omega))
  have bound : x ≤ origin x u V := Nat.le_add_right ..
  have ls := left.change (t:=a') (by decide) (by decide) (by
    intro j hj
    have low := left.2.2.1
    simp only [List.length_map] at hj
    exact keep j (by unfold sizeSafe; omega) (by omega))
  have rs := right.change (t:=a') (by decide) (by decide) (by
    intro j hj
    have low := right.2.2.1
    simp only [List.length_map] at hj
    exact keep j (by unfold sizeSafe; omega) (by omega))
  obtain ⟨t,d,ev,out,_,_,frame,cost⟩ := FuseK.scaled_plan_eval hK one ok hx hy
    ((fixed 49 (by decide) (by decide)).trans base)
    num
    ((fixed 46 (by decide) (by decide)).trans len) (by omega)
    last budget hp hq hs fits pos digit ls rs (by omega) (by omega) size he limit input bits
  rw [vol]
  refine ⟨t,d,cost,ev,frame,?_⟩
  intro s same z o ho target
  have orig := out z o ho target
  have hi := (answerAddr_bounds plan x u hK c₀ pos z o target).2
  unfold answerAddr at hi ⊢
  rw [same _ (by omega),orig,Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.pow_pos (by decide)))]

end MSSC.RAM.Flow.BankK
