import MSSC.PackCombinationsState

/-! Polynomial-time indexing and decoding of ordinary binary masks
with a prescribed number of ones. -/
namespace MSSC.Edition2.Combinations
open Covering.Quota

variable {I : Type} {S : Scope I} {d a x i : I → Nat}

theorem read_rank (hd : Reads S d) (_ha : Reads S a) (hx : Reads S x) (D : Poly S.n d) :
    Reads S (fun j => rank (d j) (a j) (x j)) := by
  have ctx := View.pick S d
  have P : Poly (S.pick d).n (fun i => i.2.val) := (D.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have P' : Poly (S.pick d).n (fun i => i.2.val+1) := (D.view ctx).le fun i => i.2.isLt
  have rem := (hx.view ctx).ones (hd.index.add (.const _ 1)) P'
  have term := ((hx.view ctx).bit hd.index P).mul (read_ways hd.index rem P)
  exact hd.sum (f:=fun j v => x j / 2^v%2 * ways v (ones (v+1) (x j))) D term

theorem read_next {s : I → State} {p : I → Nat}
    (hd : Reads S d) (D : Poly S.n d) (pos : Reads S p) (P : Poly S.n p)
    (acc : Reads S (fun j => (s j).pack (d j))) (ok : ∀ j, (s j).Fits (d j)) :
    Reads S (fun j => ((s j).next (p j)).pack (d j)) := by
  have u := (Reads.const S 2).power hd D
  have output := (acc.mod u).congr fun j => (unpack (ok j)).1
  have index := ((acc.div u).mod u).congr fun j => (unpack (ok j)).2.1
  have quota := ((acc.div u).div u).congr fun j => (unpack (ok j)).2.2
  have count := read_ways pos quota P
  have current := output.add ((Reads.const S 2).power pos P)
  have rest := (index.sub count).add (u.mul (quota.sub (.const _ 1)))
  apply (index.ite_lt count acc (current.add (u.mul rest))).congr
  intro j
  dsimp only [State.next]
  split <;> rfl

theorem read_unrank (hd : Reads S d) (ha : Reads S a) (hi : Reads S i)
    (D : Poly S.n d) (ok : ∀ j, i j < ways (d j) (a j)) :
    Reads S (fun j => unrank (d j) (a j) (i j)) := by
  let f := fun j v => (run (d j) (a j) (i j) v).pack (d j)
  have u := (Reads.const S 2).power hd D
  have r : Reads S (fun j => f j (d j)) := by
    apply Gauss.scanNat (d:=f) hd D (D.add (D.add D))
      (fun j _ h => pack_lt (state_fits (ok j) (Nat.le_of_lt h)))
      ((Reads.const S 0).add (u.mul (hi.add (u.mul ha))))
    intro J E p k ctx idx _ lt acc
    have pos := (hd.view ctx).sub (idx.add (.const _ 1))
    exact read_next (s:=fun j => run (d (p j)) (a (p j)) (i (p j)) (k j))
      (hd.view ctx) (D.view ctx) pos ((D.view ctx).le fun _ => Nat.sub_le ..)
      acc (fun j => state_fits (ok _) (Nat.le_of_lt (lt j)))
  exact (r.mod u).congr fun j =>
    (unpack (state_fits (ok j) (Nat.le_refl _))).1.trans (result ..)

end MSSC.Edition2.Combinations
