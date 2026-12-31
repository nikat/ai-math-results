import MSSC.PackRoundSchedule
import MSSC.PackGaussRead

/-! Computing the common width and all round parameters on the RAM.
The square root is obtained by counting positive squares at most n.
The scan for the logarithm costs a polynomial in the bit budget. -/
namespace MSSC.Edition2.Rounds

theorem sqrt_iff (a n : Nat) : a*a ≤ n ↔ a ≤ n.sqrt := by
  constructor
  · intro p
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_le_of_lt (Nat.lt_succ_sqrt n)
      (Nat.le_trans (Nat.mul_le_mul lt lt) p)
  · intro p
    exact Nat.le_trans (Nat.mul_le_mul p p) (Nat.sqrt_le n)

theorem square_count (n k : Nat) :
    nsum (fun j => if (j+1)*(j+1) ≤ n then 1 else 0) k = min k n.sqrt := by
  induction k with
  | zero => simp [nsum]
  | succ k ih =>
    rw [nsum,ih]
    have := sqrt_iff (k+1) n
    split <;> omega

variable {I : Type} {S : Scope I} {n K j t : I → Nat}

theorem read_h (a : Reads S n) (p : Poly S.n n) : Reads S (fun i => h (n i)) := by
  have ctx := View.pick S n
  have idx := a.index.add (.const _ 1)
  have term := (idx.mul idx).ite_le (a.view ctx) (.const _ 1) (.const _ 0)
  apply Reads.add _ (.const _ 1)
  exact (a.sum (f:=fun i x => if (x+1)*(x+1) ≤ n i then 1 else 0) p term).congr
    fun i => by
      have := h_le (n i)
      unfold h at this
      rw [square_count,Nat.min_eq_right (by omega)]

theorem read_log (a : Reads S n) (p : Poly S.n n) (b : Reads S K)
    (l : ∀ i, (K i).log2 ≤ n i) : Reads S (fun i => (K i).log2) :=
  Gauss.read_log (a.add (.const _ 1)) (p.add (.const _ 1)) b fun i =>
    Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.succ_le_succ (l i)))

theorem read_jMax (a : Reads S n) (p : Poly S.n n) (b : Reads S K)
    (l : ∀ i, (K i).log2 ≤ n i) : Reads S (fun i => jMax (n i) (K i)) :=
  (((read_log a p b l).add (.const _ 1)).div (read_h a p)).add (.const _ 1)

theorem read_d (a : Reads S n) (p : Poly S.n n) (r : Reads S j) :
    Reads S (fun i => d (n i) (j i)) := r.mul (read_h a p)

theorem read_e (a : Reads S n) (p : Poly S.n n) (r : Reads S j) :
    Reads S (fun i => e (n i) (j i)) := (read_d a p r).add ((Reads.const _ 5).mul r)

theorem read_tau (a : Reads S n) (p : Poly S.n n) (b : Reads S K)
    (l : ∀ i, (K i).log2 ≤ n i) (v : Reads S t) (r : Reads S j) :
    Reads S (fun i => tau (n i) (K i) (t i) (j i)) :=
  v.min ((read_d a p r).sub ((read_log a p b l).sub v))

end MSSC.Edition2.Rounds
