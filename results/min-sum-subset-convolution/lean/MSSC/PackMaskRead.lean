import MSSC.PackMaskCount

/-! Constant-register programs for the two mask coordinate maps. -/
namespace MSSC.Edition2
open Masks MSSC.Edition2.Suffix

variable {I : Type} {S : Scope I} {n s x : I → Nat}

theorem Reads.gather (N : Reads S n) (a : Reads S s) (b : Reads S x) (cap : Poly S.n n) :
    Reads S (fun i => Masks.gather (n i) (s i) (x i)) := by
  have ctx := View.pick S n
  have small : Poly (S.pick n).n (fun i => i.2.val) :=
    (cap.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have d := (a.view ctx).ones N.index small
  have p := (Reads.const _ 2).power d (small.le fun _ => ones_le ..)
  exact N.sum (f:=fun i j => 2^(Edition2.ones j (s i)) * (cell (s i) j * cell (x i) j)) cap
    (p.mul (((a.view ctx).bit N.index small).mul ((b.view ctx).bit N.index small)))

theorem Reads.scatter (N : Reads S n) (a : Reads S s) (b : Reads S x) (cap : Poly S.n n) :
    Reads S (fun i => Masks.scatter (n i) (s i) (x i)) := by
  have ctx := View.pick S n
  have small : Poly (S.pick n).n (fun i => i.2.val) :=
    (cap.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have p := (Reads.const _ 2).power N.index small
  have d := (a.view ctx).ones N.index small
  have v := (b.view ctx).bit d (small.le fun _ => ones_le ..)
  exact N.sum (f:=fun i j => 2^j * (cell (s i) j * cell (x i) (Edition2.ones j (s i)))) cap
    (p.mul (((a.view ctx).bit N.index small).mul v))

theorem Reads.and (a : Reads S s) (b : Reads S x) (N : Reads S n) (cap : Poly S.n n)
    (hx : ∀ i, x i < 2^n i) :
    Reads S (fun i => s i &&& x i) := by
  exact Read.congr (N.scatter a (N.gather a b cap) cap)
    fun i => congrArg Nat.cast (scatter_gather _ _ _ (hx i))

theorem Reads.flip (b : Reads S x) (N : Reads S n) (cap : Poly S.n n)
    (hx : ∀ i, x i < 2^n i) :
    Reads S (fun i => Suffix.flip (n i) (x i)) :=
  b.xor (((Reads.const _ 2).power N cap).sub (.const _ 1)) N cap hx
    fun i => by have := Nat.two_pow_pos (n i); omega

end MSSC.Edition2
