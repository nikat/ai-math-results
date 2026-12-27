module

public import Tag9.Signal

@[expose] public section

/-! Binary differences used by the seven-symbol clock. -/
namespace Shared
open Tag9 (Mask delta differences delta_tail differences_pow)

theorem dif_add (a b : Nat) (g : Mask) :
    differences (a+b) g = differences b (differences a g) := by
  induction a generalizing g with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (delta g)

theorem dif_xor (n : Nat) (a b : Mask) (t : Int) :
    differences n (fun i => a i ^^ b i) t = (differences n a t ^^ differences n b t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [delta_tail,delta,ih]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem dif_clear {n : Nat} {g : Mask} {t : Int}
    (h : ∀ j, t-n ≤ j → j ≤ t → g j = false) : differences n g t = false := by
  induction n generalizing t with
  | zero => exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [delta_tail,delta,ih (fun j a b => h _ (by omega) b),
      ih (fun j a b => h _ (by omega) (by omega))]
    rfl

variable {u : Nat}

theorem triple_difference (a : Mask) (pow : ∃ k : Nat, u=2^k) (t : Int) :
    differences (3*u) a t =
      (a t ^^ a (t-u) ^^ a (t-↑(2*u:Nat)) ^^ a (t-↑(3*u:Nat))) := by
  obtain ⟨k,rfl⟩ := pow
  rw [show 3*2^k=2^k+2^(k+1) by rw [Nat.pow_succ];omega,dif_add,differences_pow,
    differences_pow,differences_pow,Nat.pow_succ]
  rw [show t-↑(2^k*2:Nat)=t-↑(2*2^k:Nat) by omega,
    show t-↑(2*2^k:Nat)-↑(2^k:Nat)=t-↑(2^k+2^k*2:Nat) by omega,Bool.xor_assoc]
  simp only [Bool.xor_assoc]

end Shared
