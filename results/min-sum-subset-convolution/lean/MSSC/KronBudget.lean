import MSSC.KronBatch

/-! Separate the finite rank witness from the arithmetic estimate. -/
namespace MSSC.Kron
open Mask Suffix
variable {p q s k m n B D r : Nat}

def workCap (B k m : Nat) := (6*B^k+1)*B^k*(m+1)

theorem charge_bound (hk : 0 < k) (hB : 0 < B)
    (hp : p ≤ B) (hq : q ≤ B) (hs : s ≤ B) (hr : r ≤ B^k) (m : Nat) :
    charge p q s k r m ≤ workCap B k m * B^m := by
  have px := Nat.pow_le_pow_left hp k
  have qx := Nat.pow_le_pow_left hq k
  have sx := Nat.pow_le_pow_left hs k
  let d := m/k+1
  refine Nat.le_trans ?_ (round_work_linear hk hB px qx hr m)
  unfold charge
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (work_bound px hr d) (work_bound qx hr d)) (Nat.pow_le_pow_left hr d))
      (work_bound hr sx d)) ?_
  unfold d
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

theorem twiceCost_of_charge {C x y z a : Nat} (size : x+y+z ≤ D*B^m)
    (work : a ≤ C * B^m) (n : Nat) :
    twiceCost x y z n a ≤ (D*n + 2*(D+C))*B^m*2^n := by
  have inputs : x+y+a ≤ D*B^m + C * B^m := by omega
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right (n*2^n) size)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2^n) inputs)))
  rw [← Nat.add_mul D (C), Nat.add_mul _ (2*_) (B^m),Nat.add_mul _ _ (2^n)]
  exact Nat.le_of_eq (by ac_rfl)

theorem twiceCost_bound {x y z a : Nat} (size : x+y+z ≤ D*B^m)
    (work : a ≤ workCap B k m * B^m) (n : Nat) :
    twiceCost x y z n a ≤ (D*n + 2*(D+workCap B k m))*B^m*2^n :=
  twiceCost_of_charge size work n

def BatchBudget (B : Nat) (hk : 0 < k) (T : Tensor3 p q s) (A : Plan p q s k)
    (a : Fin p) (b : Fin q) (c : Fin s) : Prop :=
  ∀ (m n u v D : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n)
    (zs : List (Word s m)), xs.length + ys.length + zs.length ≤ D*B^m →
    let t := batch hk A a b c u v xs ys zs
    2*t.2 ≤ (D*n + 2*(D+workCap B k m))*B^m*2^n ∧
    ∀ i : Addr n, weight i = u+v →
      t.1.map (fun x => x.atMask i) = zs.map (fun z => disjointSum T u v xs ys z i)

theorem batch_budget {T : Tensor3 p q s} {A : Plan p q s k} {a : Fin p} {b : Fin q} {c : Fin s}
    (hk : 0 < k) (ok : Tensor.Represents T A) (one : T a b c = 1)
    (hB : 0 < B) (hp : p ≤ B) (hq : q ≤ B) (hs : s ≤ B) (hr : A.length ≤ B^k) :
    BatchBudget B hk T A a b c := by
  intro m n u v D xs ys zs size
  refine ⟨?_,batch_correct hk ok one u v xs ys zs⟩
  rw [batch_cost]
  exact twiceCost_bound size (charge_bound hk hB hp hq hs hr m) n

/-- This implication needs a single rank witness at the target budget.
RankInput is a sufficient external hypothesis. -/
theorem batch_profile {T : Tensor3 p q s} {a : Fin p} {b : Fin q} {c : Fin s}
    (one : T a b c = 1) (rank : Profile.RankInput T)
    (hp : p ≤ 2^Profile.budgetBits) (hq : q ≤ 2^Profile.budgetBits) (hs : s ≤ 2^Profile.budgetBits) :
    ∃ (k : Nat) (hk : 0 < k) (A : Plan p q s k),
      Tensor.Represents T A ∧ A.length ≤ (2^Profile.budgetBits)^k ∧
      BatchBudget (2^Profile.budgetBits) hk T A a b c := by
  obtain ⟨m₀,witness⟩ := rank _ Profile.diskChecked
  obtain ⟨A,ok,cap⟩ := witness (m₀+1) (Nat.le_succ _)
  exact ⟨m₀+1,Nat.zero_lt_succ _,A,ok,cap,
    batch_budget _ ok one (Nat.pow_pos (by decide)) hp hq hs cap⟩

end MSSC.Kron
