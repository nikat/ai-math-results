import MSSC.SliceRotate
import MSSC.SliceRoom

/-! The same finite loop computes every power of a fixed rectangular
matrix. Registers 20 and 21 swap after each sweep. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q s d L H W k w i r : Nat} {m t v : Mem}
  {M : Kron.Matrix p q} {f : Nat → Int}

variable {C n R : Nat}

def power (M : Kron.Matrix p q) := Cmd.loop 23 2 (rotate M)

def Saved (s d R : Nat) (m t : Mem) :=
  ∀ j, j < 10 ∨ 25 < j → j < s ∨ s+R ≤ j → j < d ∨ d+R ≤ j → t j = m j

def front (s d : Nat) : Nat → Nat
  | 0 => s
  | i+1 => front d s i

theorem power_eval (free : Buffers H W s d R) (cap : C*(max p q)^n ≤ R)
    (pos : 0 < p) (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ j, j < C*p^n → (f j).natAbs ≤ 2^w) (bits : 2*k*n+w+2 ≤ W)
    (src : Tape s (C*p^n) f m) (head : Head s d (C*p^n) n p q m)
    (height : n+2 ≤ W) :
    ∃ t, Eval H W (power M) m t (powerCost p q n C) ∧
      Head (front s d n) (front d s n) (C*q^n) 0 p q t ∧
      Tape (front s d n) (C*q^n) (Kron.rotateAll M n C f) t ∧ Saved s d R m t := by
  have reg := free.last.down (j:=23) (by have := free.src; omega)
  induction n generalizing w s d C f m with
  | zero =>
    simp only [front,Kron.rotateAll,Nat.pow_zero,Nat.mul_one] at src head ⊢
    exact ⟨m,.done reg (by rw [head.left]; decide),head,src,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have room := free.room pos cap
    have nxt := capacity_step cap
    have size := input_cap nxt
    rw [Nat.mul_assoc] at size
    rw [Nat.mul_succ (2*k)] at bits
    rw [Nat.pow_succ',Nat.mul_left_comm C] at src head hv
    obtain ⟨u,body,hu,arr,same⟩ := rotate_eval room pos hp hc hv (by omega) src head (by omega)
    have valid := Kron.rotateSlice_bound M f (C*p^n) hp hc hv
    rw [←Nat.mul_assoc q C] at hu arr valid
    obtain ⟨t,tail,ht,output,keep⟩ :=
      ih free.flip nxt valid (by omega) arr hu (by omega)
    rw [front,front,Kron.rotateAll,Nat.pow_succ' (m:=q),Nat.mul_left_comm C,
      ←Nat.mul_assoc q C,powerCost]
    rw [show C*p^n*(q*(6*p+3)+6)+13 = 1+(C*p^n*(q*(6*p+3)+6)+11)+1 by omega]
    refine ⟨_,.again reg (by rw [head.left]; omega) body (reg.down (by decide))
      (Int.le_of_eq hu.zero) tail,ht,output,?_⟩
    intro j hj a b
    exact (keep j hj b a).trans (same j hj (by omega))

end MSSC.RAM.Flow.SliceK
