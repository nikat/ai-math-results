import MSSC.PackLinked
import MSSC.PackWalshPlan

/-! The rectangular inequality and a linear address map suffice to
generate a normalized RAM kernel for the actual unscaled mixed letter. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open MSSC.Pack Covering Kron MosaicK

variable {s r k J A B C P : Nat} (L : Spec s r)
  (lin : ∀ i, Mask.LinearMask (fun a => L.action a i))
  (room : L.need + L.q ≤ L.h) (tail : Nat) (bound : tail ≤ s-L.h)
  (x : L.x = L.need + (s-L.h-tail)) (y : L.y = L.q+tail)
  (w digit : Nat) (pos : 0 < digit)
  (hx : L.R*2^L.t*Quota.ways s L.x ≤ J) (hy : Quota.ways s L.y ≤ J)
  (hz : L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) ≤ J)

include lin room bound x y pos hx hy hz

theorem walsh_generated (h : Kron.Fits (Walsh.scaled L) J) :
    let D := Kron.generate (Walsh.scaled L) J h
    ∃ E : ScaledEngine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r D.k J w digit,
      E.T = L.T ∧ E.δ = L.h-L.q ∧ E.plan = D.terms := by
  obtain ⟨a,b,c,one⟩ := L.has_one room tail bound x y (fun i => Mask.mask_zero _ (lin i))
  obtain ⟨dx,dy,dz⟩ := L.dimensions
  have small := Nat.le_trans (Nat.le_of_eq dy) hy
  have budget := Nat.lt_of_lt_of_le L.ys_pos small
  let D := Kron.generate (Walsh.scaled L) J h
  exact ⟨⟨L.h-L.q,L.T,D.terms,a,b,c,D.pos,one,(generate_spec h).1,budget,
    Nat.le_trans (Nat.le_of_eq dx) hx,small,Nat.le_trans (Nat.le_of_eq dz) hz,
    (generate_spec h).2,pos⟩,rfl,rfl,rfl⟩

theorem walsh_engine
    (pa : 0 < A) (pb : 0 < B) (pc : 0 < C) (pk : 0 < k)
    (rate : (A*B+B*C+C*A)^2 < 4*A*B*C*P)
    (rows : L.R^k ≤ 2^A) (cols : L.zs.length^k ≤ (2^L.t)^k*2^B)
    (inner : L.xs.length^k ≤ 2^C) (small : (2^L.t)^k*2^P < J^k) :
    ∃ K, ∃ E : ScaledEngine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit,
      E.T = L.T ∧ E.δ = L.h-L.q := by
  have h := Walsh.scaled_fits L lin pa pb pc pk rate rows cols inner small
  obtain ⟨E,eq,delta,_⟩ := L.walsh_generated lin room tail bound x y w digit pos hx hy hz h
  exact ⟨_,E,eq,delta⟩

omit lin room bound x y pos hx hy hz in
theorem scale_width {m K δ L β : Nat} (pos : 0 < K) (size : m < L) :
    δ*K*(m/K+1)+(m/K+1)+2 ≤ (L+β+2)^(δ*K+2) := by
  have bound := Nat.le_trans (round_lengths pos m).1 size
  have g : δ*K+1 ≤ (L+β+2)^(δ*K+1) :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=δ*K+1))) (Nat.pow_le_pow_left (by omega) _)
  have left := Nat.mul_le_mul_right (m/K+1) g
  rw [Nat.succ_mul] at left
  rw [Nat.pow_succ _ (δ*K+1)]
  have h := Nat.mul_le_mul_left ((L+β+2)^(δ*K+1)) (show m/K+1+2 ≤ L+β+2 by omega)
  rw [Nat.mul_add _ (m/K+1)] at h
  have p : 0 < (L+β+2)^(δ*K+1) := Nat.pow_pos (by omega)
  omega

end MSSC.RAM.Flow.LetterK.Spec
