import MSSC.PackRepeated

/-! A finite alphabet table and any polynomial number of its
identical copies admit a uniform score program. The local function
is a compile-time constant of the program. -/
namespace MSSC.Edition2
open Mask
variable {I : Type} {S : Scope I} {k v : I → Nat}

theorem Reads.lookup (idx : Reads S v) (f : Nat → Int) (m : Nat)
    (small : ∀ x, v x ≤ m) : Read S (fun x => f (v x)) := by
  induction m generalizing v f with
  | zero =>
    exact (Read.literal S (f 0)).congr fun x => congrArg f (Nat.eq_zero_of_le_zero (small x)).symm
  | succ m ih =>
    have prev := idx.sub (.const _ 1)
    have rest := ih prev (fun i => f (i+1)) (fun x => by have := small x; omega)
    apply (Read.ifPos idx rest (.literal S (f 0))).congr
    intro x
    split
    · congr 1; omega
    · congr 1; omega

namespace Binary
variable {w : Nat}

theorem repeat_read (s : Metric w) (idx : Reads S v) (count : Reads S k)
    (small : Poly S.n k) :
    Read S (fun x => s.eval (v x) (k x)) := by
  let d := fun x i => s.eval (v x) i
  apply Read.fold (d:=d) count small (Read.literal _ 1)
  let ctx := View.fold S k d
  have size : Poly (S.fold k d).n (fun i => i.2.val) :=
    (small.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have pos := Read.fold_index count d
  have bit := (Reads.const _ w).mul pos
  have bits := (Poly.const _ w).mul size
  have denom := (Reads.const _ 2).power bit bits
  have slot := ((idx.view ctx).div denom).mod (.const _ (2^w))
  have value := slot.lookup (fun a => s.f (unravel w a)) (2^w)
    (fun i => Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)))
  have lim : Short (fun a : Cursor k => S.n a.1) (fun a => d a.1 a.2.val) :=
    short_of_power ((Poly.const _ (word s.total)).mul size) (fun _ => s.eval_small ..)
  exact (Read.acc (S:=S) (d:=d) lim).mul value

theorem repeated_available (s : Metric w) (count : Reads S k) (small : Poly S.n k) :
    Available S (fun x => w*k x) (fun x => s.repeated (k x)) := by
  constructor
  · intro J D p ctx i idx inside
    apply (repeat_read s idx (count.view ctx) (small.view ctx)).congr
    intro y
    rw [← Metric.eval_eq,Nat.mod_eq_of_lt (inside y)]
  · exact ((Read.literal S s.total).power count small).congr fun _ =>
      (Metric.total_repeated ..).symm

variable {u : I → Nat} {a : (x : I) → Metric (u x)} {b : (x : I) → Metric (v x)}

theorem Available.pair (A : Available S u a) (B : Available S v b)
    (width : Reads S u) (small : Poly S.n u) :
    Available S (fun x => u x+v x) (fun x => (a x).pair (b x)) := by
  constructor
  · intro J D p ctx i idx bound
    have pow := ((Reads.const S 2).power width small).view ctx
    have l := A.feed ctx _ (idx.mod pow) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    have r := B.feed ctx _ (idx.div pow) (fun y => loose_high (bound y))
    apply (l.mul r).congr
    intro y
    simp only [Metric.pair,low,high,offset_unravel (bound y)]
  · exact (A.total.mul B.total).congr fun _ => (Metric.total_pair ..).symm

end Binary
end MSSC.Edition2
