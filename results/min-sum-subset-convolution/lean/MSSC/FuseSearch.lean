import MSSC.FusePlan

/-! The fixed plan may also come from deterministic search, if
feasibility has been established. The generator runs before the RAM
program is emitted. No data-dependent plan is selected. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {d e J : Nat} {a₀ : Fin p} {b₀ : Fin q} {c₀ : Fin s} {plan : Plan p q s k}

def Supports (T : Tensor3 p q s) (J : Nat) (a₀ : Fin p) (b₀ : Fin q) (c₀ : Fin s)
    (hk : 0 < k) (plan : Plan p q s k) : Prop :=
  ∀ (b n Q u w A B M L E H W x a c j h β : Nat) (m : Mem)
    (xs : List (Raw p n b (n/k+1))) (ys : List (Raw q n b (n/k+1)))
    (_hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (_hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    (prog : Program) (pc : Nat) (state : State)
    (_code : Contains prog pc ((command u (combined b (factors plan))).emit pc)) (_init : At H W pc m state)
    (_base : m 49 = x) (_power : m 29 = ↑(n/k+1 : Nat)) (_len : m 46 = Q)
    (_start : 80 ≤ x) (_last : Addr H W (origin x u Q+8*needed plan b n Q))
    (pos : 0 < Q) (_digit : 0 < u)
    (_left : Source m H W a 4 5 M w ((xs.map (bundle hk a₀)).map encode))
    (_right : Source m H W c 6 7 M w ((ys.map (bundle hk b₀)).map encode))
    (_sx : a+3*xs.length ≤ x ∨ origin x u Q+8*needed plan b n Q ≤ a)
    (_sy : c+3*ys.length ≤ x ∨ origin x u Q+8*needed plan b n Q ≤ c)
    (_size : n < L) (_he : E ≤ L) (_limit : Q ≤ (L+β+2)^j * 2^E)
    (_input : M+w ≤ (L+β+2)^h)
    (_bits : (L+β+2)^groupWidthDegree (combined b (factors plan)).widthConstant j u h ≤ W),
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
           result.elapsed ≤ state.elapsed + l*W^2 ∧ space result ≤ H*W

theorem supports_plan (hk : 0 < k) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents T plan)
    (budget : 0 < J) (hp : p ≤ J) (hq : q ≤ J) (hs : s ≤ J) (fits : plan.length ≤ J^k) :
    Supports T J a₀ b₀ c₀ hk plan := by
  intro b n Q u w A B M L E H W x a c j h β m xs ys hx hy prog pc state
    code init base power len start last
  exact linked_plan hk one ok hx hy code init base power len start last budget hp hq hs fits

theorem supports_generated (one : T a₀ b₀ c₀ = 1)
    (budget : 0 < J) (hp : p ≤ J) (hq : q ≤ J) (hs : s ≤ J) (fits : Fits T J) :
    let D := generate T J fits
    Supports T J a₀ b₀ c₀ D.pos D.terms :=
  supports_plan _ one (generate_spec fits).1 budget hp hq hs (generate_spec fits).2

theorem supports_profile (one : T a₀ b₀ c₀ = 1)
    (hp : p ≤ 2^Profile.budgetBits) (hq : q ≤ 2^Profile.budgetBits)
    (hs : s ≤ 2^Profile.budgetBits) (rank : Profile.RankInput T) :
    let D := generate T (2^Profile.budgetBits) (profile_fits rank)
    Supports T (2^Profile.budgetBits) a₀ b₀ c₀ D.pos D.terms :=
  supports_generated one (Nat.two_pow_pos _) hp hq hs (profile_fits rank)

end MSSC.RAM.Flow.FuseK
