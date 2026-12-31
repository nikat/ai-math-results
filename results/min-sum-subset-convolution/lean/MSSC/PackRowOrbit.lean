import MSSC.PackLinearMask

/-! The outer projection and its canonical coordinates. We work
in the compressed order of the set bits of s. No choice of
complement or tie-breaking convention enters the interface. -/
namespace MSSC.Edition2.Masks
open Binary Gauss

structure Orbit where
  w : Nat
  e : Nat
  t : Nat
  n : Nat
  s : Nat

namespace Orbit

variable (p : Orbit)

def width := ones p.n p.s
def motion (j : Nat) := gather p.n p.s (act p.w p.e j p.t)
def matrix := columns p.width p.motion p.t
def degree := rank p.width p.matrix p.t
def height := p.width - p.degree
def row (x : Nat) := coset p.width p.matrix p.t x
def key (x : Nat) := coord p.width p.matrix p.t x
def value (i k : Nat) := Gauss.word p.width p.matrix p.t i k
def representative (i : Nat) := p.value i 0
def address (k : Nat) := lift p.width p.matrix p.t k
def donor (i j : Nat) := p.representative i ^^^ p.motion j

theorem degree_le : p.degree ≤ p.t := rank_columns ..
theorem degree_width : p.degree ≤ p.width := rank_width ..
theorem dimension : p.height+p.degree = p.width := Nat.sub_add_cancel p.degree_width

theorem motion_lt (j : Nat) : p.motion j < 2^p.width := gather_lt ..
theorem motion_linear : Linear p.motion := by
  intro a b
  unfold motion
  have e : act p.w p.e (a ^^^ b) p.t = act p.w p.e a p.t ^^^ act p.w p.e b p.t :=
    act_linear ..
  rw [e,gather_xor]

theorem row_lt {x : Nat} (h : x < 2^p.width) : p.row x < 2^p.height := coset_lt _ _ h
theorem key_lt (x : Nat) : p.key x < 2^p.degree := coord_lt ..

theorem value_lt {i k : Nat} (hi : i < 2^p.height) (hk : k < 2^p.degree) :
    p.value i k < 2^p.width := word_lt hi hk

theorem representative_lt {i : Nat} (hi : i < 2^p.height) :
    p.representative i < 2^p.width := p.value_lt hi (Nat.two_pow_pos _)

theorem donor_lt {i : Nat} (hi : i < 2^p.height) (j : Nat) :
    p.donor i j < 2^p.width := Nat.xor_lt_two_pow (p.representative_lt hi) (p.motion_lt j)

theorem readback (x : Nat) : p.value (p.row x) (p.key x) = x := word_pair ..

theorem row_value (i : Nat) {k : Nat} (hk : k < 2^p.degree) :
    p.row (p.value i k) = i := coset_word i hk

theorem key_value (i : Nat) {k : Nat} (hk : k < 2^p.degree) :
    p.key (p.value i k) = k := coord_word i hk

theorem address_lt (k : Nat) : p.address k < 2^p.t := lift_lt ..

theorem transport (i : Nat) {k : Nat} (hk : k < 2^p.degree) (j : Nat) :
    p.donor i (j ^^^ p.address k) = p.value i k ^^^ p.motion j := by
  have eq : p.motion (p.address k) = p.value 0 k :=
    (p.motion_linear.apply p.motion_lt (p.address_lt _)).symm.trans (act_lift hk)
  rw [donor,p.motion_linear,eq,show p.value i k = p.representative i ^^^ p.value 0 k
    from word_xor i hk,Nat.xor_assoc,Nat.xor_comm (p.value 0 k)]

theorem at_cell (x j : Nat) :
    p.donor (p.row x) (j ^^^ p.address (p.key x)) = x ^^^ p.motion j := by
  rw [p.transport _ (p.key_lt x),p.readback]

theorem multiplicity :
    (List.range (2^p.t)).countP (fun j => p.motion j == 0) = 2^(p.t-p.degree) :=
  p.motion_linear.kernel p.motion_lt p.t

end Orbit
end MSSC.Edition2.Masks
