import SerialTag32.BurstLength
import SerialTag32.InputLength

/-! Uniform bound for the very same encoding as Compact.universal.
Here there are m+1 rows. The integer size parameter is within a
constant factor of (m+1) log₂(m+2), also for the one-row case. -/
namespace SerialTag32.Compact
open Source Stacks Eco
variable {m : Nat}

def cost (m : Nat) := (m+1)*(m.log2+1)
def K (p : Program (m+1)) := 2^(23+Burst.exponent (machine p))
def H (p : Program (m+1)) := 4*ByteMachine.width (machine p)

theorem smallPower (n : Nat) : 2^(n.log2+1) ≤ 2*(n+1) := by
  by_cases e : n=0
  · subst n;decide
  rw [Nat.pow_succ];have := Nat.log2_self_le e;omega

theorem fixed (p : Program (m+1)) :
    K p + H p + 9 ≤ 10^26 * cost m := by
  let M := machine p
  let N := ByteMachine.width M
  let d := Burst.domain M
  have l : d = 43+(m.log2+1) := by
    change 16+(m.log2+1)+2+25 = _;omega
  have sl : N ≤ 2*(d+1) := smallPower d
  have hn : N ≤ 90*(m.log2+1) := by omega
  have h : m.log2 ≤ m := Nat.log2_le_self _
  have hn' : N ≤ 90*(m+1) := by omega
  have h2 : 2^d ≤ 2^44*(m+1) := by
    rw [l,Nat.pow_add]
    have := Nat.mul_le_mul_left (2^43) (smallPower m)
    omega
  have a := Nat.mul_le_mul hn' hn
  have b := Nat.mul_le_mul h2 hn
  rw [Nat.mul_mul_mul_comm] at a b
  have c := Burst.program_len N d (ByteMachine.room M)
    (Transducer.logic N (ByteMachine.control M))
  have f : (Burst.routine M).body.length+2 ≤
      576*(N*N)+696*N+66*(2^d*N)+2048 := c
  have e := smallPower ((Burst.routine M).body.length+2)
  have lb : m+1 ≤ (m+1)*(m.log2+1) := by rw [Nat.mul_succ];omega
  change 2^(23+(((Burst.routine M).body.length+2).log2+1))+4*N+9 ≤
    10^26*((m+1)*(m.log2+1))
  rw [Nat.pow_add]
  omega

theorem exact_length (p : Program (m+1)) (s : Source.State (Fin (m+1))) :
    (encode p s).length = 2*(K p + H p + 8*(init s).cap + 9) := by
  let M := machine p
  let b := entry (init s) false
  have h : b.state.length = M.width := len (init s).pc (.exec none false)
  have eq : b.u.length = 4*(init s).cap ∧ b.w.length = 4*(init s).cap :=
    ⟨(Wide.sizes (frameBuffer (begin_ok s).1)).1,(Wide.sizes (frameBuffer (begin_ok s).1)).2.1⟩
  change (Loop.initial (Burst.routine M) (Burst.exponent M) (ByteMachine.startBanks M b)).length = _
  rw [Space.compiled _ _ _ (ByteMachine.valid _ _),Space.start_size _ _ h,eq.1,eq.2]
  unfold K H M;omega

theorem encoder_upper (p : Program (m+1)) (x y : Bits) :
    (input p x y).length ≤ 10^27 * (cost m + x.length + y.length) := by
  rw [input,exact_length]
  have a := fixed p
  have b : (init (Source.start x y m)).cap < 4*(x.length+y.length+2) := by
    have e := (initial_fits (x.length+y.length)).2.1
    change initCap (x.length+y.length) < _;omega
  have pos : 0 < cost m := Nat.mul_pos (by omega) (by omega)
  omega

end SerialTag32.Compact
