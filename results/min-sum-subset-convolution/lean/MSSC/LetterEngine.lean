import MSSC.LetterOne
import MSSC.MosaicLinked
import MSSC.FuseSearch

/-! A feasible integral plan fixes the mixed engine before any input
is read. The profile theorem states the rank hypothesis explicitly.
At a larger budget the one-copy construction requires no such input. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open Covering Kron MosaicK

variable {s r J K : Nat} (L : Spec s r)

/-- One term per input pair, also allowing space for every output letter. -/
def productBudget :=
  max (L.R*2^L.t*Quota.ways s L.x*Quota.ways s L.y)
    (L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))))

variable (room : L.need + L.q ≤ L.h) (tail : Nat) (bound : tail ≤ s-L.h)
  (x : L.x = L.need + (s-L.h-tail)) (y : L.y = L.q+tail)
  (zero : ∀ i k, L.action (Mask.zeroAddr L.t) i k = false)
  (w digit : Nat) (pos : 0 < digit)

include room bound x y zero pos

theorem engine_of_plan
    (hx : L.R*2^L.t*Quota.ways s L.x ≤ J) (hy : Quota.ways s L.y ≤ J)
    (hz : L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) ≤ J)
    (hk : 0 < K)
    (plan : Plan (L.R*2^L.t*L.xs.length) L.ys.length (L.R*L.zs.length) K)
    (ok : Tensor.Represents L.T.tensor plan) (fits : plan.length ≤ J^K) :
    ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit,
      E.T = L.T ∧ E.plan = plan := by
  obtain ⟨a,b,c,one⟩ := L.has_one room tail bound x y zero
  obtain ⟨dx,dy,dz⟩ := L.dimensions
  have small := Nat.le_trans (Nat.le_of_eq dy) hy
  have budget := Nat.lt_of_lt_of_le L.ys_pos small
  exact ⟨⟨L.T,plan,a,b,c,hk,one,ok,budget,Nat.le_trans (Nat.le_of_eq dx) hx,small,
    Nat.le_trans (Nat.le_of_eq dz) hz,fits,pos⟩,rfl,rfl⟩

theorem engine_generated
    (hx : L.R*2^L.t*Quota.ways s L.x ≤ J) (hy : Quota.ways s L.y ≤ J)
    (hz : L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) ≤ J)
    (fits : Kron.Fits L.T.tensor J) :
    let D := Kron.generate L.T.tensor J fits
    ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r D.k J w digit,
      E.T = L.T ∧ E.plan = D.terms :=
  L.engine_of_plan room tail bound x y zero w digit pos hx hy hz
    (Kron.generate _ _ fits).pos _ (generate_spec fits).1 (generate_spec fits).2

theorem engine_exists
    (hx : L.R*2^L.t*Quota.ways s L.x ≤ J) (hy : Quota.ways s L.y ≤ J)
    (hz : L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) ≤ J)
    (fits : Kron.Fits L.T.tensor J) :
    ∃ K, ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit,
      E.T = L.T := by
  obtain ⟨E,same,_⟩ := L.engine_generated room tail bound x y zero w digit pos hx hy hz fits
  exact ⟨_,E,same⟩

theorem engine_profile
    (hx : L.R*2^L.t*Quota.ways s L.x ≤ 2^Profile.budgetBits)
    (hy : Quota.ways s L.y ≤ 2^Profile.budgetBits)
    (hz : L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) ≤ 2^Profile.budgetBits)
    (rank : Profile.RankInput L.T.tensor) :
    ∃ K, ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K
      (2^Profile.budgetBits) w digit, E.T = L.T :=
  L.engine_exists room tail bound x y zero w digit pos hx hy hz (profile_fits rank)

theorem engine_padded
    (hx : L.R*2^L.t*Quota.ways s L.x ≤ 2^Profile.leftBits)
    (hy : Quota.ways s L.y ≤ 2^Profile.rightBits)
    (hz : L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) ≤ 2^Profile.outputBits)
    (rank : Profile.RankInput L.T.tensor) :
    ∃ K, ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K
      (2^Profile.budgetBits) w digit, E.T = L.T :=
  L.engine_profile room tail bound x y zero w digit pos
    (Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (by decide)))
    (Nat.le_trans hy (Nat.pow_le_pow_right (by decide) (by decide)))
    (Nat.le_trans hz (Nat.pow_le_pow_right (by decide) (by decide))) rank

theorem engine_trivial :
    ∃ E : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r 1
      L.productBudget w digit, E.T = L.T ∧ E.plan = trivialPlan L.T.tensor := by
  obtain ⟨dx,dy,_⟩ := L.dimensions
  have px : 0 < L.R*2^L.t*Quota.ways s L.x := by
    rw [←dx]
    exact Nat.mul_pos (Nat.mul_pos L.rows (Nat.two_pow_pos _)) L.xs_pos
  have py : 0 < Quota.ways s L.y := dy ▸ L.ys_pos
  have cap : L.R*2^L.t*Quota.ways s L.x*Quota.ways s L.y ≤ L.productBudget :=
    Nat.le_max_left ..
  refine L.engine_of_plan room tail bound x y zero w digit pos
    (Nat.le_trans (Nat.le_mul_of_pos_right _ py) cap)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ px) cap) (Nat.le_max_right ..)
    Nat.zero_lt_one _ (trivialPlan_correct L.T.tensor) ?_
  rw [trivialPlan_length,Nat.pow_one,dx,dy]
  exact cap

end MSSC.RAM.Flow.LetterK.Spec
