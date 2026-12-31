import Std

/-! Strict comparisons of integer powers for the three rates. -/
namespace MSSC.Pack.Rates

theorem gain (b a n : Nat) : (b+a*n)*b^n ≤ b*(b+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (b+a) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    refine Nat.le_trans ?_ (by simpa only [Nat.mul_assoc] using h :
      (b+a*n)*b^n*(b+a) ≤ b*((b+a)^n*(b+a)))
    have e : (b+a*(n+1))*(b^n*b)+a*a*n*b^n = (b+a*n)*b^n*(b+a) := by grind
    omega

theorem reciprocal (d s n : Nat) : (d-s*n)*(d+s)^n ≤ d*d^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : (d-s*(n+1))*(d+s) ≤ (d-s*n)*d := by
      by_cases e : d ≤ s*(n+1)
      · rw [Nat.sub_eq_zero_of_le e,Nat.zero_mul]; exact Nat.zero_le _
      have h := Nat.sub_add_cancel (Nat.le_of_not_le e)
      have g := Nat.sub_add_cancel (show s*n ≤ d by rw [Nat.mul_succ] at e; omega)
      have a : d-s*n = (d-s*(n+1))+s := by rw [Nat.mul_succ] at h ⊢; omega
      rw [a,Nat.add_mul,Nat.mul_add]
      exact Nat.add_le_add_left (by rw [Nat.mul_comm s d]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (d-s*(n+1))*(d+s)*(d+s)^n := by ac_rfl
      _ ≤ (d-s*n)*d*(d+s)^n := Nat.mul_le_mul_right _ p
      _ = ((d-s*n)*(d+s)^n)*d := by ac_rfl
      _ ≤ _ := by rw [← Nat.mul_assoc d (d^n)]; exact Nat.mul_le_mul_right _ ih

variable {M d s P A y z c e : Nat}

theorem factor (m : M = (c+2)*y) (n : Nat) :
    (M+2*y*n)*c^n ≤ M*(c+2)^n := by
  have h := Nat.mul_le_mul_left y (gain c 2 n)
  have g := Nat.mul_le_mul_left (2*y) (Nat.pow_le_pow_left (show c ≤ c+2 by omega) n)
  rw [m]
  calc
    _ = y*((c+2*n)*c^n)+2*y*c^n := by grind
    _ ≤ y*(c*(c+2)^n)+2*y*(c+2)^n := Nat.add_le_add h g
    _ = _ := by grind

def lower (c e y z P : Nat) := (c^z*e^y)^P
def upper (c e y z P : Nat) := ((c+2)^z*(e+2)^y)^P

theorem both (pm : 0 < M) (a : M = (c+2)*y) (b : M = (e+2)*z) :
    (M+4*y*z*P)*lower c e y z P ≤ M*upper c e y z P := by
  have h := Nat.mul_le_mul (factor a (z*P)) (factor b (y*P))
  have l : M*(M+4*y*z*P) ≤ (M+2*y*(z*P))*(M+2*z*(y*P)) := by
    have u : M*(M+4*y*z*P)+(2*y*(z*P))*(2*z*(y*P)) =
        (M+2*y*(z*P))*(M+2*z*(y*P)) := by grind
    omega
  apply Nat.le_of_mul_le_mul_left _ pm
  simp only [lower,upper,Nat.mul_pow,← Nat.pow_mul]
  rw [← Nat.mul_assoc M (M+4*y*z*P)]
  refine Nat.le_trans (Nat.mul_le_mul_right _ l) ?_
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

theorem margin {u v : Nat} (e : M=d+3*s) (pv : 0 < v) (lt : u < v)
    (big : v*(3*s+u)<M) : M*d < (M+v)*(d-u) := by
  have g := Nat.le_mul_of_pos_left (3*s+u) pv
  have du : u ≤ d := by omega
  have g' := Nat.sub_add_cancel du
  have le := Nat.mul_le_mul_left M lt
  rw [Nat.mul_succ] at le
  have p : M*d+M+v*(3*s+u) = M*(d-u)+M*u+M+v*(3*s+u) := by
    have eq : M*d = M*(d-u)+M*u := by rw [← Nat.mul_add,g']
    rw [eq]
  have q : v*M = v*(3*s+u)+v*(d-u) := by
    rw [← Nat.mul_add]
    exact congrArg (v*·) (by omega)
  rw [Nat.add_mul]
  rw [Nat.mul_comm M v] at le
  omega

theorem win (pd : 0 < d) (pc : 0 < c) (pe : 0 < e) (a : M=(c+2)*y) (b : M=(e+2)*z)
    (u : M*d < (M+4*y*z*P)*(d-s*(s*A))) (pm : 0 < M) :
    lower c e y z P*(d+s)^(s*A) < upper c e y z P*d^(s*A) := by
  have pos : 0 < lower c e y z P := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos pc) (Nat.pow_pos pe))
  have h := Nat.mul_lt_mul_of_pos_right u (Nat.mul_pos pos (Nat.pow_pos (n:=s*A)
    (show 0 < d+s by omega)))
  have k := Nat.mul_le_mul (both (P:=P) pm a b) (reciprocal d s (s*A))
  apply Nat.lt_of_mul_lt_mul_left (a:=M*d)
  exact Nat.lt_of_lt_of_le h (by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using k)

end MSSC.Pack.Rates
