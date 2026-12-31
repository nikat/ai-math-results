import MSSC.PackGaussMove

/-! Traversing the recorded involutions in the forward and reverse
directions. Both traversals are uniform in the matrix dimensions. -/
namespace MSSC.Edition2.Gauss
variable {I : Type} {S : Scope I} {w a t v : I → Nat}

theorem read_apply (width : Reads S w) (bits : Reads S a) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (value : Reads S v) (hv : ∀ x, v x < 2^w x) :
    Reads S (fun x => applyTo (w x) (a x) (v x) (t x)) := by
  apply scanNat (d:=fun x => applyTo (w x) (a x) (v x)) count T W
    (fun x _ _ => apply_lt _ _ (hv x)) value
  intro J D p i ctx idx P _ acc
  exact read_move (width.view ctx) (bits.view ctx) idx (W.view ctx) P acc
    fun j => apply_lt _ _ (hv (p j))

def back (w a t x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => move w a (t-(i+1)) (back w a t x i)

theorem back_lt {w x : Nat} (a t i : Nat) (hx : x < 2^w) : back w a t x i < 2^w := by
  induction i with
  | zero => exact hx
  | succ i ih => exact pivot_lt _ (part_lt ..) ih

theorem back_eq (w a t x : Nat) {i : Nat} (hi : i ≤ t) :
    undo w a (t-i) (back w a t x i) = undo w a t x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq := ih (by omega)
    rw [show t-i = (t-(i+1))+1 by omega,undo] at eq
    exact eq

theorem read_undo (width : Reads S w) (bits : Reads S a) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (value : Reads S v) (hv : ∀ x, v x < 2^w x) :
    Reads S (fun x => undo (w x) (a x) (t x) (v x)) := by
  have run : Reads S (fun x => back (w x) (a x) (t x) (v x) (t x)) := by
    apply scanNat (d:=fun x => back (w x) (a x) (t x) (v x)) count T W
      (fun x _ _ => back_lt _ _ _ (hv x)) value
    intro J D p i ctx idx P _ acc
    have pos := (count.view ctx).sub (idx.add (.const _ 1))
    exact read_move (width.view ctx) (bits.view ctx) pos (W.view ctx)
      ((T.view ctx).le fun _ => Nat.sub_le ..) acc fun j => back_lt _ _ _ (hv (p j))
  apply run.congr
  intro x
  simpa only [Nat.sub_self,undo] using back_eq (w x) (a x) (t x) (v x) (Nat.le_refl _)

theorem read_embed (width : Reads S w) (bits : Reads S a) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (value : Reads S v) :
    Reads S (fun x => embed (w x) (a x) (v x) (t x)) := by
  apply scanNat (d:=fun x => embed (w x) (a x) (v x)) count T T
    (fun _ _ h => Nat.lt_of_lt_of_le (embed_lt ..)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt h))) (.const _ 0)
  intro J D p i ctx idx P _ acc
  have r := read_row (width.view ctx) (bits.view ctx) idx (W.view ctx) P
  have c := read_col (width.view ctx) (bits.view ctx) idx (W.view ctx) P
  have cap := (W.view ctx).le (fun j => show row _ (a (p j)) (i j) ≤ w (p j) from Nat.min_le_left ..)
  have digit := (value.view ctx).bit r cap
  have used := c.ite_lt ((Reads.const _ 2).power r cap) (.const _ 0) digit
  exact acc.add (((Reads.const _ 2).power idx P).mul used)

end MSSC.Edition2.Gauss
