import MSSC.PackBernoulli

/-! A single positive power absorbs three integral polynomial losses.
The power may be constrained to multiples of any positive scale. -/
namespace MSSC.Pack.Rates

variable {b a K M r : Nat}

theorem doubling (pb : 0 < b) (h : b < a) (hr : b ≤ r) : 2*b^r ≤ a^r := by
  have p := gain b 1 r
  rw [Nat.one_mul] at p
  apply Nat.le_of_mul_le_mul_left _ pb
  rw [← Nat.mul_assoc b 2,Nat.mul_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hr b))
    (Nat.le_trans p (Nat.mul_le_mul_left b (Nat.pow_le_pow_left h r)))

def absorbs (C p b a n : Nat) := C*(n+1)^p*b^n < a^n

theorem absorb {C p k : Nat} (pb : 0 < b) (h : b < a) (hr : b ≤ r)
    (hc : C ≤ k) (hk : r*(2*p+1)+1 ≤ k) :
    absorbs C p b a (r*((2*p+1)*k)) := by
  let n := r*((2*p+1)*k)
  have sq : n+1 ≤ k*k := by
    have u := Nat.mul_le_mul_right k hk
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc r] at u
    unfold n
    omega
  have g : C*(n+1)^p < 2^((2*p+1)*k) := by
    have l := Nat.lt_two_pow_self (n:=k)
    have u := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_le_of_lt hc l)
      (Nat.pow_le_pow_left (Nat.le_trans sq
        (Nat.mul_le_mul (Nat.le_of_lt l) (Nat.le_of_lt l))) p)
      (Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
    rw [← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add,
      show k+(k+k)*p=(2*p+1)*k by grind] at u
    exact u
  have e := Nat.pow_le_pow_left (doubling pb h hr) ((2*p+1)*k)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at e
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos pb)) e

theorem simultaneous {u v w U V W a b c : Nat}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (fu : u < U) (fv : v < V) (fw : w < W)
    (p : Nat) (pm : 0 < M) :
    ∃ n, 0 < n ∧ M ∣ n ∧ absorbs a p u U n ∧ absorbs b p v V n ∧ absorbs c p w W n := by
  let r := M*(u+v+w)
  have pr : 0 < r := Nat.mul_pos pm (by omega)
  have l : u+v+w ≤ r := Nat.le_mul_of_pos_left _ pm
  let k := r*(2*p+1)+1+a+b+c
  have pk : 0 < k := by unfold k; omega
  have h : r*(2*p+1)+1 ≤ k := by unfold k; omega
  refine ⟨r*((2*p+1)*k),Nat.mul_pos pr (Nat.mul_pos (by omega) pk),
    Nat.dvd_trans (Nat.dvd_mul_right M (u+v+w)) (Nat.dvd_mul_right _ _),
    absorb hu fu (by omega) (by unfold k; omega) h,
    absorb hv fv (by omega) (by unfold k; omega) h,
    absorb hw fw (by omega) (by unfold k; omega) h⟩

theorem dyadic {P : Nat} (p : 0 < P) (pb : 0 < b) :
    ∃ m, 0 < m ∧ b < 2^(m*P) ∧ 2^(m*P) ≤ 2^P*b := by
  refine ⟨b.log2/P+1,Nat.succ_pos _,(Nat.log2_lt (Nat.ne_of_gt pb)).mp
    ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)),?_⟩
  rw [Nat.succ_mul,Nat.pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)) (Nat.log2_self_le (Nat.ne_of_gt pb)))

end MSSC.Pack.Rates
