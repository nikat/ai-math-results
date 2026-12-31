import MSSC.KronFactor
import MSSC.KronReindex

/-! Combine independent tensor factorizations over the integers.
The second coordinate varies fastest in every flattened index. -/
namespace MSSC.Kron

variable {p q s r a b c d : Nat}

def pairFin (i : Fin a) (j : Fin b) : Fin (a*b) :=
  ⟨i.val*b+j.val, by
    have bound := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at bound
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) bound⟩

private theorem right_pos (k : Fin (a*b)) : 0 < b :=
  Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)

def leftFin (k : Fin (a*b)) : Fin a :=
  ⟨k.val/b, (Nat.div_lt_iff_lt_mul (right_pos k)).mpr k.isLt⟩

def rightFin (k : Fin (a*b)) : Fin b :=
  ⟨k.val%b, Nat.mod_lt _ (right_pos k)⟩

theorem pairFin_val (i : Fin a) (j : Fin b) :
    (pairFin i j).val = i.val*b+j.val := rfl

theorem leftFin_val (k : Fin (a*b)) : (leftFin k).val = k.val/b := rfl

theorem rightFin_val (k : Fin (a*b)) : (rightFin k).val = k.val%b := rfl

@[simp] theorem leftFin_pairFin (i : Fin a) (j : Fin b) :
    leftFin (pairFin i j) = i := by
  apply Fin.ext
  change (i.val*b+j.val)/b = i.val
  rw [Nat.mul_comm,Nat.mul_add_div (by have := j.isLt; omega),
    Nat.div_eq_of_lt j.isLt,Nat.add_zero]

@[simp] theorem rightFin_pairFin (i : Fin a) (j : Fin b) :
    rightFin (pairFin i j) = j := by
  apply Fin.ext
  change (i.val*b+j.val)%b = j.val
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

@[simp] theorem pairFin_eta (k : Fin (a*b)) :
    pairFin (leftFin k) (rightFin k) = k := by
  apply Fin.ext
  change k.val/b*b+k.val%b = k.val
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem pairFin_inj {i x : Fin a} {j y : Fin b} :
    pairFin i j = pairFin x y ↔ i = x ∧ j = y := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg leftFin h,by simpa using congrArg rightFin h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem sigma_pair (f : Fin (a*b) → Int) :
    sigma (a*b) f = sigma a (fun i => sigma b (fun j => f (pairFin i j))) := by
  let term (k : Fin (a*b)) (i : Fin a) (j : Fin b) :=
    if k = pairFin i j then f k else 0
  have row (k : Fin (a*b)) : sigma a (fun i => sigma b (term k i)) = f k := by
    have outer (i : Fin a) (ne : i ≠ leftFin k) : sigma b (term k i) = 0 := by
      apply sigma_eq_zero
      intro j
      apply ite_eq_right
      intro eq
      exact ne (by rw [eq,leftFin_pairFin])
    have inner (j : Fin b) (ne : j ≠ rightFin k) : term k (leftFin k) j = 0 := by
      apply ite_eq_right
      intro eq
      exact ne ((congrArg rightFin eq).trans (rightFin_pairFin _ _)).symm
    rw [sigma_single _ _ outer,sigma_single _ _ inner]
    simp [term]
  have col (i : Fin a) (j : Fin b) :
      sigma (a*b) (fun k => term k i j) = f (pairFin i j) := sigma_delta _ f
  have swap : sigma (a*b) (fun k => sigma a (fun i => sigma b (term k i))) =
      sigma a (fun i => sigma (a*b) (fun k => sigma b (term k i))) :=
    sigma_swap _ _ _
  rw [funext row] at swap
  rw [swap]
  apply congrArg (sigma a)
  funext i
  rw [sigma_swap _ _ (fun k => term k i),funext (col i)]

def tensorPair (T : Tensor3 p q s) (U : Tensor3 a b c) : Tensor3 (p*a) (q*b) (s*c) :=
  fun i j k =>
    T (leftFin i) (leftFin j) (leftFin k) * U (rightFin i) (rightFin j) (rightFin k)

theorem tensorPair_get (T : Tensor3 p q s) (U : Tensor3 a b c)
    (i : Fin p) (j : Fin q) (k : Fin s) (x : Fin a) (y : Fin b) (z : Fin c) :
    tensorPair T U (pairFin i x) (pairFin j y) (pairFin k z) = T i j k * U x y z := by
  simp [tensorPair]

def matrixPair (X : Matrix p q) (Y : Matrix a b) : Matrix (p*a) (q*b) :=
  fun i j => X (leftFin i) (leftFin j) * Y (rightFin i) (rightFin j)

theorem matrixPair_get (X : Matrix p q) (Y : Matrix a b)
    (i : Fin q) (j : Fin p) (x : Fin b) (y : Fin a) :
    matrixPair X Y (pairFin i x) (pairFin j y) = X i j * Y x y := by
  simp [matrixPair]

namespace Factor

def pair (F : Factor p q s r) (G : Factor a b c d) :
    Factor (p*a) (q*b) (s*c) (r*d) :=
  ⟨matrixPair F.left G.left, matrixPair F.right G.right, matrixPair F.out G.out⟩

theorem Exact.pair {F : Factor p q s r} {G : Factor a b c d}
    {T : Tensor3 p q s} {U : Tensor3 a b c} (ok : F.Exact T) (hg : G.Exact U) :
    (F.pair G).Exact (tensorPair T U) := by
  intro i j k
  rw [sigma_pair,tensorPair,←ok,←hg,←sigma_right]
  apply congrArg (sigma r)
  funext l
  rw [←sigma_left]
  apply congrArg (sigma d)
  funext h
  simp only [Factor.pair,matrixPair,leftFin_pairFin,rightFin_pairFin]
  ac_rfl

end Factor
end MSSC.Kron
