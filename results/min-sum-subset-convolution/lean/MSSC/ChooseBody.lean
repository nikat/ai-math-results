import MSSC.ChooseOne
import MSSC.ChooseWrite

/-! Add the selected free mask to the base labels. The target field
on the left varies with the mask and the second field on the right
is fixed. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

variable {ps : List Piece} {A B : Nat} {side : Bool}

def label (side : Bool) (A B v : Nat) : OrderK.Entry :=
  (A+v,↑(B+(if side then v else 0) : Nat))

def body (side : Bool) := Cmd.seq one (.seq (writeLabel side) advance)

def safe (j : Nat) := j < 11 ∨ j = 22 ∨ j = 25 ∨ j = 26 ∨ 27 < j

instance (j : Nat) : Decidable (safe j) := by unfold safe; infer_instance

def Keeps (b r : Nat) (m t : Mem) :=
  ∀ j, safe j → j < b ∨ b+2*r ≤ j → t j = m j

theorem body_eval (side : Bool) (h : StateAt m a b A B ps.length q (r+1)) (src : Input m a ps)
    (lt : q < volume ps) (size : width ps ≤ n) (sum : mass ps ≤ 2^n)
    (fst : A ≤ 2^n) (snd : B ≤ 2^n)
    (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps))
    (hi : 80 ≤ b) (far : Addr H W (b+2*(r+1))) :
    ∃ t l, l ≤ price ps+12 ∧ Eval H W (body side) m t l ∧
      StateAt t a (b+2) A B ps.length (q+1) r ∧
      t b = (label side A B (unrank ps q)).1 ∧ t (b+1) = (label side A B (unrank ps q)).2 ∧
      Keeps b 1 m t := by
  have cap := Nat.le_trans (volume_le ps) (Nat.pow_le_pow_right (by decide) size)
  have bound := Nat.le_trans (unrank_le lt) sum
  have fit (i : Nat) (hi : i ≤ 2^n+2^n) : Data W (i : Int) := by
    rw [←Nat.mul_two,←Nat.pow_succ] at hi
    exact Nat.le_trans (Kron.width_of_pow (m:=n+1) (by simpa using hi)) (by omega)
  obtain ⟨s,l,time,ev,out,fr⟩ := one_eval h src lt size sum bits lo last
  obtain ⟨u,write,x,y,dst,save⟩ := writeLabel_eval side
    ((fr _ (by decide)).trans h.zero) ((fr _ (by decide)).trans h.one)
    ((fr _ (by decide)).trans h.first) ((fr _ (by decide)).trans h.second)
    out ((fr _ (by decide)).trans h.dst) hi (far.down (by omega)) (fit _ (by omega))
    (fit _ (by split <;> omega))
  have same (j : Nat) (hj : j < 11 ∨ 21 < j ∧ j ≠ 23) (away : j < b ∨ b+2 ≤ j) :=
    (save j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (fr j (by omega))
  obtain ⟨t,run,next,rank,keep⟩ := advance_eval
    ((same _ (by decide) (by omega)).trans h.rem) ((same _ (by decide) (by omega)).trans h.index)
    ((same _ (by decide) (by omega)).trans h.one) (last.down (by omega)) (far.down (by omega))
    (fit _ (by omega))
  have frame : Keeps b 1 m t := by
    intro j hj away
    unfold safe at hj
    exact (keep j (by omega)).trans (same j (by omega) (by omega))
  exact ⟨_,_,by omega,ev.seq (write.seq run),
    ⟨(frame _ (by decide) (by omega)).trans h.zero,(frame _ (by decide) (by omega)).trans h.one,
     (frame _ (by decide) (by omega)).trans h.first,(frame _ (by decide) (by omega)).trans h.second,
     (keep _ (by decide)).trans dst,next,(frame _ (by decide) (by omega)).trans h.src,
     (frame _ (by decide) (by omega)).trans h.len,rank⟩,
    (keep _ (by omega)).trans x,(keep _ (by omega)).trans y,frame⟩

end MSSC.RAM.Flow.QuotaK
