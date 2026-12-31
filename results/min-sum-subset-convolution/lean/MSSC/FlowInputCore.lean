import MSSC.FlowInput
import MSSC.FlowCore
import MSSC.FlowMono

/-!
Compose the concrete input relocation with a structured counting body.
All input addresses and register allocations have been discharged for
the prologue. The body still has to supply the original count tape.
-/
namespace MSSC.RAM.Flow.Copy
variable {n β d w a : Nat}

theorem input_allowance (n β d : Nat) (rate : n ≤ a) :
    inputBound n β + (n+β+2)^d * 2^a ≤ (n+β+2)^(d+13) * 2^a ∧
    max (256*2^n) ((n+β+2)^d * 2^a) ≤ (n+β+2)^(d+13) * 2^a := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  have one : 1 ≤ P^d := Nat.pow_pos (by omega)
  have le := Nat.mul_le_mul one (Nat.pow_le_pow_right (by decide : 0 < 2) rate)
  rw [Nat.one_mul] at le
  have pos := Nat.two_pow_pos n
  have m₁ := Nat.mul_le_mul_left P (show 1 ≤ P^d*2^a by omega)
  have m₂ := Nat.mul_le_mul_right (P^d*2^a) two
  rw [Nat.mul_one] at m₁
  have grow : 4096 ≤ P^12 := Nat.pow_le_pow_left two 12
  have room := Nat.mul_le_mul_right (P*(P^d*2^a)) grow
  have eq : P^(d+13)*2^a = P^12*(P*(P^d*2^a)) := by
    rw [Nat.pow_add,Nat.pow_succ P 12]; ac_rfl
  unfold P inputBound at *
  omega

theorem input_words (n β w : Nat) :
    max (n+4*β+14) ((n+β+2)^w) ≤ (n+β+2)^(w+4) := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  have one : 1 ≤ P^w := Nat.pow_pos (by omega)
  have eight : 8 ≤ P^3 := Nat.pow_le_pow_left two 3
  have h₁ := Nat.mul_le_mul one (Nat.mul_le_mul_right P eight)
  have h₂ := Nat.pow_le_pow_right (show 0 < P by omega) (show w ≤ w+4 by omega)
  rw [← Nat.pow_succ,← Nat.pow_add] at h₁
  change 1*(8*P) ≤ P^(w+4) at h₁
  unfold P at *
  omega

/-- The particular body is independent of n, β and the two tables.
The entry memory is constrained only through the header and arrays. -/
def Body (c : Cmd) (d w : Nat) (e : Nat → Nat) : Prop :=
  ∀ n β : Nat, 0 < n → 0 < β → ∀ f g : Table n, Bounded β f → Bounded β g →
  ∀ m, Arrays β f g m → ∃ t k,
    Eval ((n+β+2)^d * 2^(1371616630*n/1000000000 + e n)) ((n+β+2)^w) c m t k ∧
    Result β f g t ∧ k ≤ (n+β+2)^d * 2^(1484513816*n/1000000000 + e n)

variable {c : Cmd} {e : Nat → Nat}

theorem positive_of_body (he : Schedule.Sublinear e) (worker : Body c d w e) :
    PositiveCore := by
  apply positive_of_eval (.seq inputs c) (d+13) (w+4) e he
  intro n β hn hb f g hf hg
  obtain ⟨s,k,cap,h,arr⟩ := inputs_eval hf hg (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨t,l,work,done,steps⟩ := worker n β hn hb f g hf hg s arr
  let H := (n+β+2)^d * 2^(1371616630*n/1000000000 + e n)
  let W := (n+β+2)^w
  have pos := Nat.two_pow_pos n
  have time := (input_allowance n β d
    (show n ≤ 1484513816*n/1000000000 + e n by omega)).1
  have mem := (input_allowance n β d
    (show n ≤ 1371616630*n/1000000000 + e n by omega)).2
  refine ⟨k+l,max (256*2^n) H,max (n+4*β+14) W,t,by omega,by omega,?_,done,
    input_words n β w,Nat.le_trans (Nat.add_le_add cap steps) time,mem⟩
  exact (h.mono (Nat.le_max_left ..) (Nat.le_max_left ..)).seq
    (work.mono (Nat.le_max_right ..) (Nat.le_max_right ..))

theorem backend_of_body (he : Schedule.Sublinear e) (worker : Body c d w e) : MixedBackend :=
  backend_of_positive (positive_of_body he worker)

theorem main_of_body (he : Schedule.Sublinear e) (worker : Body c d w e) : MainClaim :=
  main_of_backend (backend_of_body he worker)

end MSSC.RAM.Flow.Copy
