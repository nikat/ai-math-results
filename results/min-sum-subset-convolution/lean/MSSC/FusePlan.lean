import MSSC.FuseInput

/-! The same integral plan and RAM code handle every prefix length.
The stream indices refer to the padded, paired words. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {d e J : Nat} {a₀ : Fin p} {b₀ : Fin q} {c₀ : Fin s} {plan : Plan p q s k}

variable {xs : List (Raw p n b (n/k+1))} {ys : List (Raw q n b (n/k+1))} {m : Mem}

def needed (plan : Plan p q s k) (b n Q : Nat) :=
  capacity (p^k) (q^k) (s^k) plan.length b (n/k+1) Q

theorem linked_plan (hk : 0 < k) (one : T a₀ b₀ c₀ = 1)
    (ok : Tensor.Represents T plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((command u (combined b (factors plan))).emit pc)) (init : At H W pc m state)
    (base : m 49 = x) (power : m 29 = ↑(n/k+1 : Nat)) (len : m 46 = Q)
    (start : 80 ≤ x) (last : Addr H W (origin x u Q+8*needed plan b n Q))
    (budget : 0 < J) (hp : p ≤ J) (hq : q ≤ J) (hs : s ≤ J) (fits : plan.length ≤ J^k)
    (pos : 0 < Q) (digit : 0 < u)
    (left : Source m H W a 4 5 M w ((xs.map (bundle hk a₀)).map encode))
    (right : Source m H W c 6 7 M w ((ys.map (bundle hk b₀)).map encode))
    (sx : a+3*xs.length ≤ x ∨ origin x u Q+8*needed plan b n Q ≤ a)
    (sy : c+3*ys.length ≤ x ∨ origin x u Q+8*needed plan b n Q ≤ c)
    (size : n < L) (he : E ≤ L) (limit : Q ≤ (L+β+2)^j * 2^E)
    (input : M+w ≤ (L+β+2)^h)
    (bits : (L+β+2)^groupWidthDegree (combined b (factors plan)).widthConstant j u h ≤ W) :
    ∃ t l, let result := RAM.run prog state l
           At H W (pc+(command u (combined b (factors plan))).size) t result ∧
           (∀ (z : Word s n) (o : Word (2^b) (n/k+1)), suffixWeight o = A+B → ∀ target : Int,
             t (origin x u Q+2*needed plan b n Q +
                 ((index (paired (packWord hk c₀ z) o)).val*Q+(Cyclic.key pos target).val)) =
               rawSum Q T xs ys z o target) ∧
           Source t H W a 4 5 M w ((xs.map (bundle hk a₀)).map encode) ∧
           Source t H W c 6 7 M w ((ys.map (bundle hk b₀)).map encode) ∧
           (∀ j, sizeSafe j → j < x ∨ origin x u Q+8*needed plan b n Q ≤ j → t j = m j) ∧
           l + 8*(needed plan b n Q + block u Q) ≤
             (L+β+2)^degree (p^k) (q^k) (s^k) plan.length b j u * (2^(E+L/u) * (J^k*J^n * 2^(b*(n/k+1)))) +
               18*(xs.length+ys.length) ∧
           result.elapsed ≤ state.elapsed + l*W^2 ∧ space result ≤ H*W := by
  have p₀ : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  have q₀ : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) b₀.isLt
  obtain ⟨t,l,atEnd,out,keep₁,keep₂,frame,cost,time,mem⟩ :=
    linked_disjoint (factors_exact ok) (bundle_layer hk a₀ hx) (bundle_layer hk b₀ hy)
      code init base power len start last (Nat.pow_pos p₀) (Nat.pow_pos q₀)
      (fits_positive one ok) pos digit left right (by rwa [List.length_map])
      (by rwa [List.length_map]) (Nat.le_trans (round_lengths hk n).1 size) he limit input bits
  rw [List.length_map,List.length_map] at cost
  refine ⟨t,l,atEnd,?_,keep₁,keep₂,frame,Nat.le_trans cost ?_,time,mem⟩
  · intro z o ho target
    exact (out (packWord hk c₀ z) o ho target).trans (bundle_eq hk one Q z o target)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (padded_volume hk budget hp hq hs fits)))) _

end MSSC.RAM.Flow.FuseK
