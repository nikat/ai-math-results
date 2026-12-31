import MSSC.PackSelectOrder
import MSSC.PackProfileMap

/-! Connect the list-based cover to the binomial products used by
the RAM and the numerical profile estimates. -/
namespace MSSC.Edition2.Rows
open Covering Covering.Quota Binary.Site

theorem ways_factorial {n k : Nat} (h : k ≤ n) :
    ways n k * (fact k * fact (n-k)) = fact n := by
  induction k generalizing n with
  | zero => simp [fact]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub,fact,Nat.mul_assoc (k+1),
        ← Nat.mul_assoc _ (k+1),take_mul_succ,Nat.mul_comm _ (n+1),
        Nat.mul_assoc,ih (by omega),fact]

def form (i j l : Nat) : Word :=
  List.replicate i 0 ++ List.replicate j 1 ++ List.replicate l 2

theorem form_length (i j l : Nat) : (form i j l).length = i+j+l := by simp [form,Nat.add_assoc]

theorem form_zero (i j l : Nat) : (form i j l).count 0 = i := by
  simp [form,List.count_replicate]

theorem form_one (i j l : Nat) : (form i j l).count 1 = j := by
  simp [form,List.count_replicate]

theorem form_two (i j l : Nat) : (form i j l).count 2 = l := by
  simp [form,List.count_replicate]

theorem form_perm {v : Word} {i j l : Nat}
    (a : v.count 0 = i) (b : v.count 1 = j) (c : v.count 2 = l) :
    v.Perm (form i j l) := by
  subst i j l
  exact canonical_perm v

theorem form_cost (i j l : Nat) : classCount (form i j l) = mass i j l := by
  apply Nat.eq_of_mul_eq_mul_right (mult_pos (form i j l))
  rw [classCount_mul,mult,form_length,form_zero,form_one,form_two,Binary.Site.mass]
  have a := ways_factorial (show i ≤ i+j+l by omega)
  have b := ways_factorial (show l ≤ j+l by omega)
  rw [show i+j+l-i=j+l by omega,← b] at a
  rw [Nat.add_sub_cancel] at a
  exact a.symm.trans (by ac_rfl)

theorem form_fixed (i : Nat) : classCount (form i 0 0) = 1 := by
  apply Nat.eq_of_mul_eq_mul_right (mult_pos (form i 0 0))
  rw [classCount_mul,mult,form_length,form_zero,form_one,form_two]
  simp [fact]

theorem form_suffix (i j : Nat) : classCount (form i j 0) = ways (i+j) i := by
  rw [form_cost,Binary.Site.mass,ways_nil,Nat.mul_one,Nat.add_zero]

variable {I : Type} {S : Scope I} {i j l : I → Nat}

theorem form_readable (x : Reads S i) (y : Reads S j) (z : Reads S l)
    (small : Poly S.n (fun a => i a+j a+l a)) :
    VectorRead S (fun a => form (i a) (j a) (l a)) :=
  let a := VectorRead.replicate (v:=fun _ => (0 : Tint)) x
    (small.le (fun _ => by omega)) (.const _ 0)
  let b := VectorRead.replicate (v:=fun _ => (1 : Tint)) y
    (small.le (fun _ => by omega)) (.const _ 1)
  let c := VectorRead.replicate (v:=fun _ => (2 : Tint)) z
    (small.le (fun _ => by omega)) (.const _ 2)
  (a.append b).append c

end MSSC.Edition2.Rows
