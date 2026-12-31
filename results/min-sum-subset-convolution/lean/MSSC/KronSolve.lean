import MSSC.KronGrouped
import MSSC.KronPad
import MSSC.KronRound

/-!
One fixed block works at all lengths. Pad by a unit entry of the
original tensor. Read out only the padded words. A single closure
captures the materialized result of the three transforms.
-/
namespace MSSC.Kron
variable {p q s k B m : Nat}

def inputGrid (hk : 0 < k) (a : Fin p) (f : Word p m → Int) : Grid (p^k) (m/k+1) :=
  grouped k (m/k+1) (extend (round_lengths hk m).2.1 a f)

def solve (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (f : Word p m → Int) (g : Word q m → Int) : (Word s m → Int) × Nat :=
  let out := (factors A).execute (m/k+1) (inputGrid hk a f) (inputGrid hk b g)
  (fun z => read (s^k) (m/k+1) out.1 (group (pad (round_lengths hk m).2.1 c z)), out.2)

theorem solve_correct {T : Tensor3 p q s} {A : Plan p q s k} {a : Fin p} {b : Fin q} {c : Fin s}
    (hk : 0 < k) (ok : Tensor.Represents T A) (one : T a b c = 1)
    (f : Word p m → Int) (g : Word q m → Int) (z : Word s m) :
    (solve hk A a b c f g).1 z = Factor.full T f g z := by
  simp only [solve,inputGrid]
  rw [execute_grouped ok,full_pad one]

def charge (p q s k r m : Nat) :=
  let d := m/k+1
  work (p^k) r d + work (q^k) r d + r^d + work r (s^k) d

theorem solve_cost (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (f : Word p m → Int) (g : Word q m → Int) :
    (solve hk A a b c f g).2 = charge p q s k A.length m :=
  Factor.execute_cost (factors A) (m/k+1) (inputGrid hk a f) (inputGrid hk b g)

def reserve (p q s k r m : Nat) := Factor.storage (p^k) (q^k) (s^k) r (m/k+1)

theorem solve_bound {A : Plan p q s k} (hk : 0 < k) (hB : 0 < B)
    (hp : p ≤ B) (hq : q ≤ B) (hs : s ≤ B) (hr : A.length ≤ B^k)
    (a : Fin p) (b : Fin q) (c : Fin s) (f : Word p m → Int) (g : Word q m → Int) :
    (solve hk A a b c f g).2 ≤ (6*B^k+1)*B^k*(m+1)*B^m ∧
    reserve p q s k A.length m ≤ 7*B^k*(m+1)*B^m := by
  have px := Nat.pow_le_pow_left hp k
  have qx := Nat.pow_le_pow_left hq k
  have sx := Nat.pow_le_pow_left hs k
  exact ⟨Nat.le_trans (Factor.execute_bound px qx sx hr (factors A) (m/k+1)
      (inputGrid hk a f) (inputGrid hk b g)) (round_work_linear hk hB px qx hr m),
    Nat.le_trans (Factor.storage_bound px qx sx hr (m/k+1)) (round_peak_linear hk hB m)⟩

end MSSC.Kron
