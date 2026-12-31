import MSSC.KronRun
import MSSC.KronIndex

/-! Iterative Kronecker transforms on consecutive arrays. A pass takes
the last input letter and puts its output letter before all the current
copies. At the end each output word has C adjacent entries. -/
namespace MSSC.Kron
variable {p q n : Nat}

def rotateSlice (M : Matrix p q) (L : Nat) (f : Nat → Int) (j : Nat) : Int :=
  if h : j/L < q then
    sigma p (fun a => f (p*(j%L)+a.val) * M ⟨j/L,h⟩ a)
  else 0

theorem rotateSlice_eq (M : Matrix p q) (f : Nat → Int) {L t : Nat}
    (ht : t < L) (b : Fin q) :
    rotateSlice M L f (b.val*L+t) = sigma p (fun a => f (p*t+a.val) * M b a) := by
  have pos : 0 < L := by omega
  rw [Nat.mul_comm b.val L]
  simp [rotateSlice,Nat.mul_add_div pos,Nat.mod_eq_of_lt ht,
    Nat.div_eq_of_lt ht,b.isLt]

def rotateAll (M : Matrix p q) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0,_,f => f
  | d+1,C,f => rotateAll M d (q*C) (rotateSlice M (C*p^d) f)

private theorem flat_lt {i j l k : Nat} (hi : i < l) (hj : j < k) : i*k+j < l*k := by
  have le := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at le
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) le

/-- Contract the final letter before applying the remaining power. -/
theorem act_last (M : Matrix p q) (f : Word p (n+1) → Int) (y : Word q (n+1)) :
    act M f y =
      act M (fun x : Word p n => sigma p (fun a => f (snoc x a)*M (y (Fin.last n)) a))
        (fun i => y i.castSucc) := by
  rw [act_succ]
  simp only [act,← sum_right,← sigma_right]
  rw [sum_sigma]
  apply congrArg (sigma p)
  funext a
  apply congrArg (sum p n)
  funext x
  ac_rfl

theorem rotateAll_eq (M : Matrix p q) (f : Nat → Int) (y : Word q n)
    {C j : Nat} (hj : j < C) :
    rotateAll M n C f ((index y).val*C+j) =
      act M (fun x => f (j*p^n+(index x).val)) y := by
  induction n generalizing f j C with
  | zero =>
    simp [rotateAll,index,act,sum,entry,Tensor.product]
  | succ n ih =>
    let b := y (Fin.last n)
    let u : Word q n := fun i => y i.castSucc
    have split : (index y).val*C+j = (index u).val*(q*C)+(b.val*C+j) := by
      change (q*(index u).val+b.val)*C+j = _
      rw [Nat.add_mul,Nat.mul_comm q (index u).val,Nat.mul_assoc,Nat.add_assoc]
    rw [rotateAll,split,ih _ u (flat_lt b.isLt hj),act_last]
    apply congrArg (fun g : Word p n → Int => act M g u)
    funext x
    have eq : (b.val*C+j)*p^n+(index x).val =
        b.val*(C*p^n)+(j*p^n+(index x).val) := by
      rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
    rw [eq,rotateSlice_eq M f (flat_lt hj (index x).isLt) b]
    apply congrArg (sigma p)
    funext a
    rw [index_snoc,Nat.pow_succ,Nat.mul_add,←Nat.mul_assoc j,Nat.mul_comm p (j*p^n),
      Nat.add_assoc]

theorem rotateSlice_partial (M : Matrix p q) (f : Nat → Int) {L t k w : Nat}
    (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ i, i < p*L → (f i).natAbs ≤ 2^w)
    (ht : t < L) (b : Fin q) {xs : List Int}
    (sub : xs.Sublist (List.ofFn (fun a => f (p*t+a.val) * M b a))) :
    xs.sum.natAbs ≤ 2^(2*k+w) := by
  have term (a : Fin p) : (f (p*t+a.val)*M b a).natAbs ≤ 2^k*2^w := by
    rw [Int.natAbs_mul,Nat.mul_comm]
    apply Nat.mul_le_mul (hc b a)
    apply hv
    rw [Nat.mul_comm p t,Nat.mul_comm p L]
    exact flat_lt ht a.isLt
  rw [Nat.two_mul,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans (sigma_sublist_bound _ _ _ term sub) (Nat.mul_le_mul_right _ hp)

theorem rotateSlice_bound (M : Matrix p q) (f : Nat → Int) (L : Nat)
    {k w : Nat} (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ i, i < p*L → (f i).natAbs ≤ 2^w) :
    ∀ i, i < q*L → (rotateSlice M L f i).natAbs ≤ 2^(2*k+w) := by
  intro i hi
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  let b : Fin q := ⟨i/L,(Nat.div_lt_iff_lt_mul pos).mpr hi⟩
  have eq : i = b.val*L+i%L := by
    rw [Nat.mul_comm b.val L]
    exact (Nat.div_add_mod i L).symm
  rw [eq,rotateSlice_eq M f (Nat.mod_lt i pos) b]
  exact rotateSlice_partial M f hp hc hv (Nat.mod_lt i pos) b (.refl _)

theorem rotateAll_bound (M : Matrix p q) (f : Nat → Int) (n C : Nat)
    {k w : Nat} (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ i, i < C*p^n → (f i).natAbs ≤ 2^w) :
    ∀ i, i < C*q^n → (rotateAll M n C f i).natAbs ≤ 2^(2*k*n+w) := by
  induction n generalizing C f w with
  | zero => simpa [rotateAll] using hv
  | succ n ih =>
    rw [rotateAll,Nat.pow_succ',Nat.mul_left_comm C q,←Nat.mul_assoc,
      Nat.mul_succ (2*k),Nat.add_assoc]
    apply ih
    rw [Nat.pow_succ',Nat.mul_left_comm C p] at hv
    rw [Nat.mul_assoc]
    exact rotateSlice_bound M f _ hp hc hv

theorem rotateAll_one (M : Matrix p q) (f : Nat → Int) (y : Word q n) :
    rotateAll M n 1 f (index y).val = act M (fun x => f (index x).val) y := by
  simpa using rotateAll_eq M f y (Nat.zero_lt_one)

end MSSC.Kron
