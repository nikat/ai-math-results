import MSSC.PackColumn

/-! Generation of the actual selected matrix at the scan rate.
Its packed value has at most wt significant bits. The command uses
only a constant number of registers beyond those used for scoring.
The price covers all intermediate addresses and candidate columns. -/
namespace MSSC.Edition2.Binary
open Mask RAM.Flow.Butterfly

variable {I : Type} {S : Scope I} {w t : I → Nat} {f : (x : I) → Addr (w x) → Int}

theorem generate (width : Reads S w) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (ready : Feed S w f) :
    Scan S (fun x => ↑(matrix (f x) (t x))) (fun x => 2^(t x+w x)) := by
  let d := fun x i => (↑(matrix (f x) i) : Int)
  let price := fun x => 2^(t x+w x)
  let P := S.fold t d
  let ctx := View.fold S t d
  have step : Scan P (fun a => d a.1 (a.2.val+1)) (fun a => price a.1) := by
    have idx := Read.fold_index count d
    have small : Poly P.n (fun i => i.2.val) :=
      (T.view ctx).le fun i => Nat.le_of_lt i.2.isLt
    have words : Short (fun a : Cursor t => S.n a.1) (fun a => d a.1 a.2.val) :=
      short_of_power ((W.view ctx).mul small) fun _ => Nat.le_of_lt (matrix_lt ..)
    have prev : Reads P (fun i => matrix (f i.1) i.2.val) := Read.acc (S:=S) (d:=d) words
    have wi := width.view ctx
    have sz := W.view ctx
    have pow := (Reads.const P 2).power (wi.mul idx) (sz.mul small)
    have best := column wi idx sz small (ready.view ctx) prev
    let z := fun a : Cursor t => (↑(offset (col (f a.1) a.2.val)) : Int)
    have val : Read (P.bind z) z := Read.bound_arg P best.short
    have next : Scan P (fun a => d a.1 (a.2.val+1))
        (fun a => (2^a.2.val+1)*2^w a.1) := by
      apply best.use
      apply ((Read.bind prev z).add ((Read.bind pow z).mul val)).congr
      intro a
      simp [d,z,matrix]
    apply next.reprice (Poly.const _ 2)
    intro a
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt a.2.isLt)
    have high : 0 < 2^t a.1 := Nat.two_pow_pos _
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show 2^a.2.val+1 ≤ 2*2^t a.1 by omega))
    dsimp only [price]
    rw [Nat.pow_add,Nat.mul_assoc]
    omega
  have scan := Scan.fold (d:=d) (T:=price) count (Read.literal _ 0) step
  apply scan.reprice T
  intro x
  exact Nat.le_of_eq (Nat.mul_comm _ _)

theorem generated_bound {n : Nat} (f : Addr n → Int) (t : Nat) :
    2^n * (addressSum t (fun a => f (unravel n (act n (matrix f t) (offset a) t))) -
      f (zeroAddr n)) ≤ (2^t-1) * addressSum n f := by
  simp only [act_full,unravel_offset]
  exact Columns.uniform t f

end MSSC.Edition2.Binary
