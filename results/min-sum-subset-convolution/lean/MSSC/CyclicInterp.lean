import Std

/-!
Integer interpolation at the nodes 0 through m. When the new node is M,
multiply a polynomial by M-X to kill its value there. The old table
then determines the differences between successive moments. The new
node fixes the constant moment. A factor of M! clears all denominators
at this step.
-/
namespace MSSC.Cyclic

private def fac : Nat → Nat
  | 0 => 1
  | m+1 => fac m * (m+1)

private theorem fac_pos (m : Nat) : 0 < fac m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private theorem divides_fac {i m : Nat} (pos : 0 < i) (le : i ≤ m) : i ∣ fac m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [fac]
    by_cases h : i = m+1
    · subst i; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

/-- Common positive scale for extracting every coefficient through degree m. -/
def scale : Nat → Int
  | 0 => 1
  | m+1 => (fac (m+1) : Int) * scale m

theorem scale_pos (m : Nat) : 0 < scale m := by
  induction m with
  | zero => decide
  | succ m ih => exact Int.mul_pos (Int.natCast_pos.mpr (fac_pos _)) ih

private def lower (A : Nat → Nat → Int) (h : Nat) : Nat → Int
  | 0 => 0
  | k+1 => A h k

private def lift (M : Nat) (A : Nat → Nat → Int) (h k : Nat) : Int :=
  ((fac M / (M-h) : Nat) : Int) * ((M : Int)*A h k - lower A h k)

private def extend (m : Nat) (A : Nat → Nat → Int) (h k : Nat) : Int :=
  if h = m+1 then
    (if 0 = k then scale (m+1) else 0) -
      ((List.range (m+1)).map (fun i => lift (m+1) A i k)).sum
  else lift (m+1) A h k

/-- The weight of the value at node h in the scaled coefficient of X^k. -/
def coeff : Nat → Nat → Nat → Int
  | 0 => fun _ k => if 0 = k then 1 else 0
  | m+1 => extend m (coeff m)

private theorem lift_eq (M : Nat) (A : Nat → Nat → Int) (h k : Nat) (lt : h < M) :
    ((M : Int)-h)*lift M A h k = (fac M : Int)*((M : Int)*A h k - lower A h k) := by
  have cancel := Nat.div_mul_cancel (divides_fac (i:=M-h) (m:=M) (by omega) (by omega))
  rw [lift,←Int.mul_assoc,Int.mul_comm ((M : Int)-h),
      ←Int.natCast_sub (by omega),←Int.natCast_mul,cancel]

private def moment (m : Nat) (f : Nat → Int) (j : Nat) : Int :=
  ((List.range (m+1)).map (fun h => f h * (h:Int)^j)).sum

private theorem moment_eq (m : Nat) (f : Nat → Int) (j : Nat) :
    moment (m+1) f j = moment m f j + f (m+1) * ((m+1 : Nat) : Int)^j := by
  unfold moment
  rw [List.range_succ (n:=m+1),List.map_append,List.sum_append]
  simp

private theorem extend_moment (m : Nat) (A : Nat → Nat → Int) (j k : Nat) :
    moment (m+1) (fun h => extend m A h k) j =
      moment m (fun h => lift (m+1) A h k) j +
      extend m A (m+1) k * ((m+1 : Nat) : Int)^j := by
  rw [moment_eq]
  congr 1
  unfold moment
  apply congrArg List.sum
  apply List.map_congr_left
  intro h hh
  have := List.mem_range.mp hh
  dsimp only
  rw [extend,ite_eq_right (by omega)]

private theorem extend_zero (m : Nat) (A : Nat → Nat → Int) (k : Nat) :
    moment (m+1) (fun h => extend m A h k) 0 =
      if 0 = k then scale (m+1) else 0 := by
  rw [extend_moment]
  simp [moment,extend]
  omega

private theorem linear_sum (l : List Nat) (f g u v : Nat → Int) (M D : Int)
    (terms : ∀ h ∈ l, M*f h - g h = D*(M*u h - v h)) :
    M*(l.map f).sum - (l.map g).sum = D*(M*(l.map u).sum - (l.map v).sum) := by
  induction l with
  | nil => simp
  | cons h l ih =>
    have first := terms h (by simp)
    have rest := ih (fun i hi => terms i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons]
    grind

private theorem moment_diff (m : Nat) (A : Nat → Nat → Int) (j k : Nat) :
    let M : Int := ↑(m+1 : Nat)
    let f := fun h => extend m A h k
    M*moment (m+1) f j - moment (m+1) f (j+1) =
      (fac (m+1) : Int) * (M*moment m (fun h => A h k) j - moment m (fun h => lower A h k) j) := by
  dsimp only
  rw [extend_moment,extend_moment,Int.pow_succ]
  have h : ((m+1 : Nat) : Int)*moment m (fun h => lift (m+1) A h k) j -
      moment m (fun h => lift (m+1) A h k) (j+1) =
      (fac (m+1) : Int) * (((m+1 : Nat) : Int)*moment m (fun h => A h k) j -
        moment m (fun h => lower A h k) j) := by
    unfold moment
    apply linear_sum
    intro i hi
    have e := lift_eq (m+1) A i k (List.mem_range.mp hi)
    rw [Int.pow_succ]
    grind
  grind

private theorem sum_zero (xs : List Nat) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs <;> simp_all

private theorem moments (m : Nat) :
    ∀ j k : Nat, j ≤ m →
      moment m (fun h => coeff m h k) j = if j = k then scale m else 0 := by
  induction m with
  | zero =>
    intro j k hj
    have : j = 0 := by omega
    subst j
    simp [moment,coeff,scale]
  | succ m ih =>
    intro j k hj
    rw [coeff]
    induction j with
    | zero => exact extend_zero m (coeff m) k
    | succ j prev =>
      have le : j ≤ m := by omega
      have low : moment m (fun h => lower (coeff m) h k) j =
          if j+1 = k then scale m else 0 := by
        cases k with
        | zero => simp [moment,lower,sum_zero]
        | succ k => simpa only [lower,Nat.succ.injEq] using ih j k le
      have eq := moment_diff m (coeff m) j k
      dsimp only at eq
      have step : scale (m+1) = (fac (m+1) : Int) * scale m := rfl
      rw [prev (by omega),ih j k le,low,step] at eq
      rw [step]
      by_cases h : j = k <;> by_cases e : j+1 = k <;> simp only [h,e,↓reduceIte] at eq ⊢ <;> grind

/-- Exact coefficient extraction for every monomial through degree m. -/
theorem interp (m j k : Nat) (hj : j ≤ m) (_hk : k ≤ m) :
    ((List.range (m+1)).map (fun h => coeff m h k * (h:Int)^j)).sum =
      if j = k then scale m else 0 :=
  moments m j k hj

end MSSC.Cyclic
