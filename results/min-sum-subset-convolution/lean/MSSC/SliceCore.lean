import MSSC.SliceContract

/-! Full coefficient identity and exact instruction count for a fixed
factorization. Only the scalar factors are hard-coded. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r a b c d H W k w n R : Nat} {m t v : Mem} {f g : Nat → Int}

variable {s : Nat}

theorem contract_value (F : Kron.Factor p q s r) (f g : Nat → Int) (z : Kron.Word s n) :
    transform F.out n (intermediate F n f g) (Kron.index z).val =
      F.contract (fun x => f (Kron.index x).val) (fun y => g (Kron.index y).val) z := by
  rw [transform_eq,Kron.Factor.contract]
  congr 1
  funext x
  rw [intermediate,transform_eq,transform_eq]

theorem full_eval {F : Kron.Factor p q s r} {T : Kron.Tensor3 p q s} (ok : F.Exact T)
    (free : Quartet H W a b c d R) (cap : volume p q s r n ≤ R)
    (args : Inputs a b c d n m) (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (hf : BoundedTape (p^n) w f) (hg : BoundedTape (q^n) w g)
    (src : Tape a (p^n) f m) (other : Tape c (q^n) g m)
    (bits : wordBound F.widthConstant w n ≤ W) :
    ∃ t, Eval H W (contract F) m t (cost p q s r n) ∧
      (∀ z : Kron.Word s n, t (a+(Kron.index z).val) =
        Kron.Factor.full T (fun x => f (Kron.index x).val) (fun y => g (Kron.index y).val) z) ∧
      Kept a b c d R m t := by
  obtain ⟨t,ev,out,save⟩ := contract_eval F free cap args p₀ q₀ r₀ hf hg src other bits
  refine ⟨t,ev,?_,save⟩
  intro z
  rw [out _ (Kron.index z).isLt,contract_value]
  exact Kron.Factor.contract_correct ok _ _ _

def perEntry (p q s r : Nat) := r*(6*p+3)+r*(6*q+3)+s*(6*r+3)+18

theorem cost_le (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (cap : volume p q s r n ≤ R) :
    cost p q s r n ≤ n*(R * perEntry p q s r + 51) + 9*R + 33 := by
  unfold volume at cap
  have xp : (max p r)^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have yp : (max q r)^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have zp : (max r s)^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have rp : r^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (by omega) _) cap
  have x := mapCost_le p₀ xp
  have y := mapCost_le q₀ yp
  have z := mapCost_le r₀ zp
  have eq : R*perEntry p q s r+51 =
      R*(r*(6*p+3)+6)+17 + (R*(r*(6*q+3)+6)+17) + (R*(s*(6*r+3)+6)+17) := by
    unfold perEntry
    simp only [Nat.mul_add]
    omega
  rw [eq,Nat.mul_add n,Nat.mul_add n]
  unfold cost pairCost
  omega

end MSSC.RAM.Flow.SliceK
