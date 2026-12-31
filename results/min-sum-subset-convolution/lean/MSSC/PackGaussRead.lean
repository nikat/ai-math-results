import MSSC.PackGaussFiber
import MSSC.PackFiniteRead
import MSSC.PackWeight

/-! Polynomial RAM scans over packed histories. The using program
supplies a width bound for every intermediate accumulator. -/
namespace MSSC.Edition2.Gauss
variable {I : Type} {S : Scope I} {t w v : I → Nat}

theorem scanNat {d : I → Nat → Nat} (count : Reads S t) (T : Poly S.n t)
    (W : Poly S.n w) (bound : ∀ x j, j < t x → d x j < 2^w x)
    (zero : Reads S (fun x => d x 0))
    (step : ∀ {J : Type} {D : Scope J} {p : J → I} {i : J → Nat}, View S D p →
      Reads D i → Poly D.n i → (∀ j, i j < t (p j)) →
      Reads D (fun j => d (p j) (i j)) → Reads D (fun j => d (p j) (i j+1))) :
    Reads S (fun x => d x (t x)) := by
  let a := fun x j => (↑(d x j) : Int)
  apply Read.fold (d:=a) count T zero
  have ctx := View.fold S t a
  have idx : Poly (S.fold t a).n (fun j => j.2.val) :=
    (T.view ctx).le fun j => Nat.le_of_lt j.2.isLt
  have small : Short (fun j : Cursor t => S.n j.1) (fun j => a j.1 j.2.val) :=
    short_of_power (W.pre (fun j : Cursor t => j.1)) fun j =>
      Nat.le_of_lt (bound _ _ j.2.isLt)
  exact step ctx (Read.fold_index count a) idx (fun j => j.2.isLt)
    (Read.acc (S:=S) (d:=a) small)

theorem log_sum (a n : Nat) :
    nsum (fun i => if 2^(i+1) ≤ a then 1 else 0) n = min n a.log2 := by
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    rw [nsum,ih]
    by_cases z : a = 0
    · subst a
      have := Nat.two_pow_pos (n+1)
      simp [Nat.not_le.mpr this]
    have := Nat.le_log2 (k:=n+1) z
    split <;> omega

theorem log_le {a n : Nat} (lt : a < 2^n) : a.log2 ≤ n := by
  by_cases z : a = 0
  · simp [z]
  exact Nat.le_of_lt ((Nat.log2_lt z).mpr lt)

theorem read_log (width : Reads S w) (W : Poly S.n w) (value : Reads S v)
    (bound : ∀ j, v j < 2^w j) : Reads S (fun j => (v j).log2) := by
  have ctx := View.pick S w
  have idx := width.index.add (.const _ 1)
  have cap : Poly (S.pick w).n (fun j => j.2.val+1) := (W.view ctx).le fun j => j.2.isLt
  have term := ((Reads.const _ 2).power idx cap).ite_le (value.view ctx) (.const _ 1) (.const _ 0)
  exact (width.sum (f:=fun j i => if 2^(i+1) ≤ v j then 1 else 0) W term).congr
    fun j => by rw [log_sum,Nat.min_eq_right (log_le (bound j))]

end MSSC.Edition2.Gauss
