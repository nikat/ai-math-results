import MSSC.PackMatrix

/-! Evaluate a packed binary matrix on the RAM in polynomial time. -/
namespace MSSC.Edition2
open Mask RAM.Flow.Butterfly
namespace Binary

variable {I J : Type} {S : Scope I} {w e j t : I → Nat}

theorem action (width : Reads S w) (word : Reads S e) (idx : Reads S j)
    (count : Reads S t) (W : Poly S.n w) (T : Poly S.n t) :
    Reads S (fun x => act (w x) (e x) (j x) (t x)) := by
  let d := fun x i => (↑(act (w x) (e x) (j x) i) : Int)
  apply Read.fold (d:=d) count T (Read.literal _ 0)
  have ctx := View.fold S t d
  have wi := width.view ctx
  have sz := W.view ctx
  have bit := Read.fold_index count d
  have small : Poly (S.fold t d).n (fun i => i.2.val) :=
    (T.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have power := (Reads.const _ 2).power wi sz
  have position := (Reads.const _ 2).power (wi.mul bit) (sz.mul small)
  have part := ((word.view ctx).div position).mod power
  have term := ((idx.view ctx).bit bit small).mul part
  have val : Short (fun a : Cursor t => S.n a.1) (fun a => d a.1 a.2.val) :=
    short_of_power (W.pre (fun a : Cursor t => a.1)) fun _ => Nat.le_of_lt (act_lt ..)
  have acc : Reads (S.fold t d) (fun i => act (w i.1) (e i.1) (j i.1) i.2.val) :=
    Read.acc (S:=S) (d:=d) val
  exact acc.xor term wi sz (fun _ => act_lt ..) (fun _ => term_lt ..)

def Feed (S : Scope I) (w : I → Nat) (f : (x : I) → Addr (w x) → Int) :=
  ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
    ∀ v : J → Nat, Reads D v → (∀ y, v y < 2^(w (p y))) →
      Read D (fun y => f (p y) (unravel (w (p y)) (v y)))

theorem Feed.view {f : (x : I) → Addr (w x) → Int} (h : Feed S w f)
    {D : Scope J} {q : J → I} (ctx : View S D q) :
    Feed D (fun x => w (q x)) (fun x => f (q x)) :=
  fun u => h (ctx.trans u)

end Binary
end MSSC.Edition2
