import ClockSpectra.KModuleSum

/-! From the independently conjugated identities and the derivative
identity at even indices to integral torsion of the central vector. -/
namespace ClockSpectra.KModule
open Lean.Grind
variable {M : Type} [IntModule M]

structure System (M : Type) [IntModule M] where
  L : Powers M
  P : Int → M → M
  Q : Int → M → M
  E : Int → M
  F : Int → M
  z : M

namespace System
variable (s : System M)

def omega := s.E 0 + s.F 0
def C (i : Int) := twice (s.P 0 (s.E i)) - s.z
def q (j : Int) := twice (s.Q j s.omega)

structure Laws : Prop where
  padd : ∀ j x y, s.P j (x+y) = s.P j x + s.P j y
  qadd : ∀ j x y, s.Q j (x+y) = s.Q j x + s.Q j y
  fixed : ∀ j, s.L.act j s.z=s.z
  pc : ∀ j i, s.P j (s.E i+s.F i) = s.z
  qc : ∀ j i, s.Q j (s.E i+s.F (i-1)) = -s.z
  shifted : ∀ j, s.Q (j+1) (s.E 1+s.F 1) = s.L.act 2 (s.Q j s.omega)
  pvector : ∀ j i, twice (s.P j (s.E i)) = s.z+s.L.act (2*j) (s.C (i-j))
  qvector : ∀ j i, twice (s.Q j (s.E i)) = -s.z+s.L.act (2*j-1) (s.C (i-j))
  derivative : ∀ u, u%2=0 → s.Q (u+1) (s.omega+(s.E 1+s.F 1)) +
    (s.P 0 (s.E u+s.F (u+1)) + s.P 1 (s.E u+s.F (u+1))) = 0

variable {s}

theorem Laws.qvalue (h : s.Laws) (i : Int) :
    s.q i= -(twice s.z)+s.L.act (2*i-1) (diff s.C (-i)) := by
  have hf := h.qc i 1
  rw [show (1:Int)-1=0 by omega,h.qadd] at hf
  have he := h.qvector i 0
  have he' := h.qvector i 1
  rw [show (0:Int)-i= -i by omega] at he
  rw [show (1:Int)-i= -i+1 by omega] at he'
  rw [q,System.omega,diff,h.qadd,s.L.sub]
  unfold twice at he he' ⊢
  grind

theorem Laws.pvalue (h : s.Laws) (u j : Int) :
    twice (s.P j (s.E u+s.F (u+1)))=twice s.z+s.L.act (2*j) (diff s.C (u-j)) := by
  have hf := h.pc j (u+1)
  rw [h.padd] at hf
  have hu := h.pvector j u
  have hv := h.pvector j (u+1)
  rw [show u+1-j=u-j+1 by omega] at hv
  rw [diff,s.L.sub,h.padd]
  unfold twice at hu hv ⊢
  grind

theorem Laws.reflected (h : s.Laws) : Reflected s.L s.q s.C s.z := by
  refine ⟨h.fixed,h.qvalue,?_⟩
  intro u hu
  have he := h.derivative u hu
  rw [h.qadd,h.shifted] at he
  have hp := h.pvalue u 0
  have hq := h.pvalue u 1
  rw [Int.mul_zero,Int.sub_zero,s.L.zero] at hp
  rw [Int.mul_one] at hq
  unfold q twice
  rw [s.L.add]
  unfold twice at hp hq
  grind

end System
end ClockSpectra.KModule
