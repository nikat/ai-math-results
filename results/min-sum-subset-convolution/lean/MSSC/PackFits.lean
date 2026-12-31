import MSSC.PackProduct
import MSSC.KronSearch

/-! Strict budget slack absorbs the cost of coefficient extraction at
an explicit finite power. The result uses the existing integer search. -/
namespace MSSC.Pack

private theorem bernoulli (r n : Nat) :
    (r+n)*r^n ≤ r*(r+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (r+1) ih
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ ≤ (r+n)*r^n*(r+1) := by
        rw [← Nat.add_assoc r n]
        have : (r+n+1)*(r^n*r) + n*r^n = (r+n)*r^n*(r+1) := by grind
        omega
      _ ≤ _ := by rw [← Nat.mul_assoc r]; exact h

private theorem gain (r : Nat) (hr : 0 < r) : 2*r^r ≤ (r+1)^r := by
  have h := bernoulli r r
  rw [← Nat.two_mul, Nat.mul_comm 2 r, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h hr

theorem overhead {r b : Nat} (d : Nat) (slack : r < b) :
    ∃ n : Nat, 0 < n ∧ r^n*(d*n+1)^3 ≤ b^n := by
  by_cases pos : r = 0
  · exact ⟨1,by decide,by simp [pos]⟩
  have hr : 0 < r := by omega
  let k := 6*(d*r)+1
  have hk : 0 < k := by unfold k; omega
  let n := r*(6*k)
  have sq : d*n+1 ≤ k*k := by
    have e : d*n = (6*(d*r))*k := by unfold n; ac_rfl
    rw [e]
    conv => rhs; lhs; unfold k
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have cub : (d*n+1)^3 ≤ 2^(6*k) := by
    have h := Nat.le_of_lt (Nat.lt_two_pow_self (n:=k))
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans sq (Nat.mul_le_mul h h)) 3)
    rw [← Nat.pow_add, ← Nat.pow_mul, show (k+k)*3 = 6*k by omega]
    exact Nat.le_refl _
  refine ⟨n,Nat.mul_pos hr (by omega),Nat.le_trans (Nat.mul_le_mul_left _ cub) ?_⟩
  have g := Nat.pow_le_pow_left (Nat.le_trans (gain r hr) (Nat.pow_le_pow_left slack r)) (6*k)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm] at g
  exact g

variable {X Y Z : Type} {T : X → Y → Z → Int} {k n : Nat}

def flatten (a : Tensor.Term (Fin k → X) (Fin k → Y) (Fin k → Z) n) :
    Tensor.Term X Y Z (k*n) where
  left x := a.left (Kron.pack x)
  right y := a.right (Kron.pack y)
  output z := a.output (Kron.pack z)

theorem flatten_correct
    {A : List (Tensor.Term (Fin k → X) (Fin k → Y) (Fin k → Z) n)}
    (h : Tensor.Represents (power T k) A) :
    Tensor.Represents T (A.map flatten) := by
  intro x y z
  rw [List.map_map]
  have eq := h (Kron.pack x) (Kron.pack y) (Kron.pack z)
  unfold power at eq
  rw [Kron.product_unpack,Kron.unpack_pack,Kron.unpack_pack,Kron.unpack_pack] at eq
  exact eq

theorem Formula.block {p q s b : Nat} {U : Kron.Tensor3 p q s}
    (F : Formula (power U k)) (hk : 0 < k) (h : F.rows.length < b^k) : Kron.Fits U b := by
  obtain ⟨n,hn,upper⟩ := overhead F.degree h
  obtain ⟨A,ha,len⟩ := F.integral_powers n
  refine ⟨k*n,Nat.mul_pos hk hn,A.map flatten,flatten_correct ha,?_⟩
  rw [List.length_map,len,Nat.pow_mul]
  exact upper

theorem Formula.fits {p q s b : Nat} {U : Kron.Tensor3 p q s}
    (F : Formula U) (h : F.rows.length < b) : Kron.Fits U b := by
  obtain ⟨n,hn,upper⟩ := overhead F.degree h
  obtain ⟨A,ha,len⟩ := F.integral_powers n
  exact ⟨n,hn,A,ha,by rw [len]; exact upper⟩

theorem integral_product_fits (a b : Nat) : Kron.Fits (mulForm a b) (a+b+2) :=
  (mulPlan a b).fits (by rw [mulPlan_size]; omega)

end MSSC.Pack
