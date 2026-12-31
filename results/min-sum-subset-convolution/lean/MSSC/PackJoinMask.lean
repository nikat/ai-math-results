import MSSC.PackPickMask

/-! A correction key is one bit per prefix position. On D it
records the common membership of E and O. Off D it records J.
After the key is fixed each side is a single binomial choice. -/
namespace MSSC.Edition2.Masks.Join
open MSSC.Edition2.Suffix

def common (d k : Nat) := d &&& k
def fixed (n d k : Nat) := flip n d &&& k
def vacant (n d k : Nat) := flip n d &&& flip n k
def mobile (n d k : Nat) := d &&& flip n k
def first (d k x : Nat) := common d k ^^^ x
def other (n d k x : Nat) := common d k ^^^ (vacant n d k ^^^ x)
def second (n d k y : Nat) := fixed n d k ^^^ y

def keyLeft (n d e o : Nat) := (d &&& e) ^^^ (flip n d &&& flip n (e ^^^ o))
def keyRight (n d j h : Nat) := h ^^^ (flip n d &&& j)
def leftIndex (n d e : Nat) := flip n d &&& e
def rightIndex (d j : Nat) := d &&& j
def remainder (n o j : Nat) := flip n (o ^^^ j)
def change (n d j : Nat) := d &&& flip n j

def Left (n d e o : Nat) :=
  ∀ u < n, if cell d u = 1 then cell e u = cell o u else cell e u + cell o u ≤ 1

def Right (n d j h : Nat) := Sub n h (change n d j)

variable {n d e k j o h x y : Nat}

theorem common_lt (hk : k < 2^n) (d : Nat) : common d k < 2^n :=
  Nat.lt_of_le_of_lt (Nat.and_le_right ..) hk

theorem fixed_lt (hk : k < 2^n) (d : Nat) : fixed n d k < 2^n :=
  Nat.lt_of_le_of_lt (Nat.and_le_right ..) hk

theorem vacant_lt (hk : k < 2^n) (d : Nat) : vacant n d k < 2^n :=
  Nat.lt_of_le_of_lt (Nat.and_le_right ..) (flip_lt hk)

theorem mobile_lt (hk : k < 2^n) (d : Nat) : mobile n d k < 2^n :=
  Nat.lt_of_le_of_lt (Nat.and_le_right ..) (flip_lt hk)

theorem first_lt (hk : k < 2^n) (hx : x < 2^n) (d : Nat) : first d k x < 2^n :=
  Nat.xor_lt_two_pow (common_lt hk d) hx

theorem other_lt (hk : k < 2^n) (hx : x < 2^n) (d : Nat) : other n d k x < 2^n :=
  Nat.xor_lt_two_pow (common_lt hk d) (Nat.xor_lt_two_pow (vacant_lt hk d) hx)

theorem second_lt (hk : k < 2^n) (hy : y < 2^n) (d : Nat) : second n d k y < 2^n :=
  Nat.xor_lt_two_pow (fixed_lt hk d) hy

theorem keyLeft_lt (he : e < 2^n) (ho : o < 2^n) (d : Nat) : keyLeft n d e o < 2^n :=
  Nat.xor_lt_two_pow (common_lt he d) (vacant_lt (Nat.xor_lt_two_pow he ho) d)

theorem keyRight_lt (hj : j < 2^n) (hh : h < 2^n) (d : Nat) : keyRight n d j h < 2^n :=
  Nat.xor_lt_two_pow hh (fixed_lt hj d)

theorem leftIndex_lt (he : e < 2^n) (d : Nat) : leftIndex n d e < 2^n := fixed_lt he d

theorem rightIndex_lt (hj : j < 2^n) (d : Nat) : rightIndex d j < 2^n := common_lt hj d

theorem remainder_lt (ho : o < 2^n) (hj : j < 2^n) : remainder n o j < 2^n :=
  flip_lt (Nat.xor_lt_two_pow ho hj)

theorem change_lt (hj : j < 2^n) (d : Nat) : change n d j < 2^n := mobile_lt hj d

end MSSC.Edition2.Masks.Join
