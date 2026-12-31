import MSSC.ScoreTypes

/-! The normalized contribution of one pool is at most the common
denominator. The score width therefore depends on the number of pools
and the denominator, independently of the chosen trial modulus. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {W a b D Q M u A : Nat} {P : Pool}

theorem count_le (Q : Nat) (fit : P.events.length ≤ P.cap) : count Q P ≤ P.cap :=
  Nat.le_trans (List.length_filter_le _ _) fit

theorem points_le (D Q : Nat) (fit : P.events.length ≤ P.cap) : points D Q P ≤ D :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (count_le Q fit) (Nat.le_max_right 1 _)))
    (Nat.mul_div_le ..)

theorem sum_le (D Q : Nat) (ps : List Pool)
    (fit : ∀ P ∈ ps, P.events.length ≤ P.cap) : sum D Q ps ≤ D * ps.length := by
  induction ps with
  | nil => simp [sum_nil]
  | cons P ps ih =>
    rw [sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (D*ps.length)]
    exact Nat.add_le_add (points_le D Q (fit _ List.mem_cons_self))
      (ih fun p hp => fit p (List.mem_cons_of_mem _ hp))

private theorem data_pow {x k : Nat} (small : x ≤ 2^k) (width : k+2 ≤ W) :
    Data W (x : Int) :=
  Nat.le_trans (Kron.width_of_pow (m:=k) (by simpa using small)) width

theorem scoreFits (ps : List Pool) (denom : D ≤ 2^a) (size : ps.length ≤ 2^b)
    (fit : ∀ P ∈ ps, P.events.length ≤ P.cap) (bits : a+b+2 ≤ W) :
    Data W (↑(sum D Q ps) : Int) := by
  apply data_pow _ bits
  rw [Nat.pow_add]
  exact Nat.le_trans (sum_le D Q ps fit) (Nat.mul_le_mul denom size)

theorem capFits (scale : M*u ≤ 2^a) (allow : A ≤ 2^a) (fit : P.events.length ≤ P.cap)
    (capacity : P.cap ≤ 2^b) (bits : a+b+2 ≤ W) :
    Data W ↑(M*u : Nat) ∧ Data W ↑(M*u*count Q P : Nat) ∧ Data W ↑(A*P.cap : Nat) := by
  refine ⟨data_pow scale (by omega),data_pow ?_ bits,data_pow ?_ bits⟩
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul scale (Nat.le_trans (count_le Q fit) capacity)
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul allow capacity

theorem common_le (ps : List Pool) (caps : ∀ P ∈ ps, P.cap ≤ 2^a) :
    Joint.common ps ≤ 2^(a*ps.length) := by
  induction ps with
  | nil => simp [Joint.common]
  | cons P ps ih =>
    have bound : den P ≤ 2^a :=
      Nat.max_le_of_le_of_le (Nat.two_pow_pos _) (caps P List.mem_cons_self)
    rw [Joint.common,List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ,
      Nat.add_comm (a*ps.length),Nat.pow_add]
    exact Nat.mul_le_mul bound (ih fun p hp => caps p (List.mem_cons_of_mem _ hp))

theorem commonFits (ps : List Pool) (caps : ∀ P ∈ ps, P.cap ≤ 2^a)
    (bits : a*ps.length+2 ≤ W) : Data W (Joint.common ps : Int) :=
  data_pow (common_le ps caps) bits

end MSSC.RAM.Flow.ScoreK
