import MSSC.KronSlice

/-! Full cost in signed scalar arithmetic. The two forward transforms,
duplicate aggregation, all three linear maps, pointwise products and
all requested inverse transforms are counted. -/
namespace MSSC.Kron
open Mask Suffix
variable {p q s k m n : Nat}
variable {T : Tensor3 p q s} {A : Plan p q s k} {a : Fin p} {b : Fin q} {c : Fin s}

def invert (t : Slices s m n) (z : Word s m) : Cube n × Nat :=
  inverseCounted fun i => t.read i z

theorem invert_correct (hk : 0 < k) (ok : Tensor.Represents T A) (one : T a b c = 1)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) (z : Word s m)
    (i : Addr n) (hi : weight i = u+v) :
    (invert (slices hk A a b c u v xs ys).1 z).1.atMask i = disjointSum T u v xs ys z i := by
  let F := pairAt T u v xs ys z
  have e : Cube.init n (fun i => (slices hk A a b c u v xs ys).1.read i z) =
      (Cube.init n F).zeta := by
    apply Cube.ext
    intro j
    rw [Cube.atMask_init,Cube.atMask_zeta,
      show (Cube.init n F).atMask = F from funext (Cube.atMask_init n F)]
    exact slices_correct hk ok one u v xs ys z j
  rw [invert,inverseCounted_value,e,Cube.mobius_zeta,Cube.atMask_init]
  unfold F pairAt disjointSum
  apply sumList_congr
  intro x
  apply sumList_congr
  intro y
  rw [restricted_union _ _ _ _ _ hi]

theorem collect_invert_cost (t : Slices s m n) (zs : List (Word s m)) :
    2 * (collect zs (invert t)).2 = zs.length * (n*2^n) := by
  induction zs with
  | nil => simp [collect]
  | cons z zs ih =>
    rw [collect]
    dsimp only
    rw [Nat.mul_add,ih,invert,inverseCounted_cost,List.length_cons,Nat.succ_mul,Nat.add_comm]

def batch (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) (zs : List (Word s m)) :
    List (Cube n) × Nat :=
  let t := slices hk A a b c u v xs ys
  let z := collect zs (invert t.1)
  (z.1,t.2 + z.2)

def twiceCost (left right out n arithmetic : Nat) :=
  (left+right+out)*(n*2^n) + 2*(2^n*(left+right+arithmetic))

theorem batch_cost (hk : 0 < k) (A : Plan p q s k) (a : Fin p) (b : Fin q) (c : Fin s)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) (zs : List (Word s m)) :
    2 * (batch hk A a b c u v xs ys zs).2 =
      twiceCost xs.length ys.length zs.length n (charge p q s k A.length m) := by
  simp only [batch]
  rw [Nat.mul_add,slices_cost,collect_invert_cost,twiceCost,Nat.add_mul (xs.length+ys.length) zs.length]
  omega

theorem batch_correct (hk : 0 < k) (ok : Tensor.Represents T A) (one : T a b c = 1)
    (u v : Nat) (xs : Columns (Fin p) m n) (ys : Columns (Fin q) m n) (zs : List (Word s m))
    (i : Addr n) (hi : weight i = u+v) :
    (batch hk A a b c u v xs ys zs).1.map (fun x => x.atMask i) =
      zs.map (fun z => disjointSum T u v xs ys z i) := by
  simp only [batch,collect_value,List.map_map,Function.comp_def,
    invert_correct hk ok one u v xs ys _ i hi]

end MSSC.Kron
