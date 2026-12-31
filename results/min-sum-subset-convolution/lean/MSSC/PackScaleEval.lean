import MSSC.PackScaleFuse

/-! Evaluate a scaled plan in the RAM and retain its exact output
multiplier for the following normalization pass. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s b n Q u k w A B M L E H W x a c j h β : Nat}
variable {T : Tensor3 p q s} {J : Nat} {a₀ : Fin p} {b₀ : Fin q} {c₀ : Fin s}
    {plan : Plan p q s k} {xs : List (Raw p n b (n/k+1))} {ys : List (Raw q n b (n/k+1))} {m : Mem}

theorem scaled_plan_eval {d : Nat} (hk : 0 < k) (one : T a₀ b₀ c₀ = 1)
    (ok : Tensor.Represents (scale d T) plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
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
    ∃ t l, Eval H W (command u (combined b (factors plan))) m t l ∧
           (∀ (z : Word s n) (o : Word (2^b) (n/k+1)), suffixWeight o = A+B → ∀ target : Int,
             t (origin x u Q+2*needed plan b n Q +
                 ((index (paired (packWord hk c₀ z) o)).val*Q+(Cyclic.key pos target).val)) =
               (2:Int)^(d*k*(n/k+1))*rawSum Q T xs ys z o target) ∧
           Source t H W a 4 5 M w ((xs.map (bundle hk a₀)).map encode) ∧
           Source t H W c 6 7 M w ((ys.map (bundle hk b₀)).map encode) ∧
           (∀ j, sizeSafe j → j < x ∨ origin x u Q+8*needed plan b n Q ≤ j → t j = m j) ∧
           l + 8*(needed plan b n Q + block u Q) ≤
             (L+β+2)^degree (p^k) (q^k) (s^k) plan.length b j u * (2^(E+L/u) * (J^k*J^n * 2^(b*(n/k+1)))) +
               18*(xs.length+ys.length) := by
  have p₀ : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  have q₀ : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) b₀.isLt
  have p₁ : 0 < p^k*2^b := Nat.mul_pos (Nat.pow_pos p₀) (Nat.two_pow_pos _)
  have q₁ : 0 < q^k*2^b := Nat.mul_pos (Nat.pow_pos q₀) (Nat.two_pow_pos _)
  have r₁ := Nat.mul_pos (scaled_positive one ok) (Nat.two_pow_pos b)
  have vol : span (p^k*2^b) (q^k*2^b) (s^k*2^b) (plan.length*2^b) (n/k+1) Q =
      needed plan b n Q := by
    rw [span,volume_pair,needed,capacity]
  have power_le := Nat.le_trans (round_lengths hk n).1 size
  obtain ⟨dim,bound⟩ := FoldK.bounds (u:=u) he limit
  obtain ⟨t,l,cost,ev,out,keep⟩ := HistK.command_eval (combined_exact b (factors_exact ok))
    base power len start (by rwa [vol]) p₁ q₁ r₁ pos digit left right
    (by rwa [vol,List.length_map,List.length_map]) (by rwa [vol,List.length_map,List.length_map])
    dim bound (Nat.le_trans (word_bound power_le bound pos input) bits)
  rw [vol] at out keep
  refine ⟨t,l,ev,?_,?_,?_,keep,?_⟩
  · intro z o ho target
    exact (query_eq pos (bundle_layer hk a₀ hx) (bundle_layer hk b₀ hy) out
      (packWord hk c₀ z) o ho target).trans (scaled_bundle_eq hk one Q z o target)
  · apply left.change (by decide) (by decide)
    intro i hi
    rw [List.length_map,List.length_map] at hi
    have := left.2.2.1
    exact keep i (by unfold sizeSafe; omega) (by omega)
  · apply right.change (by decide) (by decide)
    intro i hi
    rw [List.length_map,List.length_map] at hi
    have := right.2.2.1
    exact keep i (by unfold sizeSafe; omega) (by omega)
  · simp only [List.length_map] at cost
    rw [←vol]
    refine Nat.le_trans (Nat.add_le_add_right cost _) (Nat.le_trans
      (record_rate p₁ q₁ r₁ pos digit power_le he limit) ?_)
    rw [volume_pair]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (padded_volume hk budget hp hq hs fits)))) _

end MSSC.RAM.Flow.FuseK
