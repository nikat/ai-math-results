import MSSC.FloorFilterArray

/-! The group order, embedded signed words and an arbitrary allowed
shift can be computed from three arrays in polynomial time. The shift
index is supplied directly. The list of shifts is never materialized. -/

namespace MSSC.FloorFilter.Packed
open MSSC.Filter MSSC.Select

open MSSC.Edition2

namespace Input
variable {I : Type} {S : Scope I} {cs : I → List Lane} {x y z : I → Int}
    {j : I → Nat}

theorem bits_read (h : Input S cs) : Reads S (fun i => bits (cs i)) := by
  have e := h.backward (fun i k => bits ((cs i).drop k))
  apply Reads.congr (e ?_ ?_ ?_) (by intro i; simp)
  · intro i; simp [bits]
  · intro i k
    exact Nat.le_trans (bits_drop _ _) (Nat.le_of_lt Nat.lt_two_pow_self)
  intro U T f a k idx ok acc
  have l := (h.view a).get idx ok
  exact ((l.width.add (.const _ 5)).add acc).congr fun i => by
    rw [List.drop_eq_getElem_cons (ok i),bits_cons]

theorem volume_read (h : Input S cs) : Reads S (fun i => volume (cs i)) :=
  (Reads.const _ 2).power h.bits_read h.short

private theorem volume_drop (cs : List Lane) (i : Nat) :
    volume (cs.drop i) ≤ volume cs :=
  Nat.pow_le_pow_right (by decide) (bits_drop _ _)

theorem word_read (h : Input S cs) (v : Read S x) :
    Reads S (fun i => word (cs i) (x i)) := by
  have e := h.backward (fun i k => word ((cs i).drop k) (x i))
  apply Reads.congr (e ?_ ?_ ?_) (by intro i; simp)
  · intro i; simp [word,encode]
  · intro i k
    have g : Good ((cs i).drop k) :=
      fun c hc => h.valid i c (List.mem_of_mem_drop hc)
    exact Nat.le_trans (Nat.le_of_lt (word_lt g _)) (volume_drop ..)
  intro U T f a k idx ok acc
  have l := (h.view a).get idx ok
  exact ((l.digit_read (v.view a)).add (l.base_read.mul acc)).congr fun i => by
    rw [List.drop_eq_getElem_cons (ok i)]; rfl

theorem bias_read (h : Input S cs) : Reads S (fun i => bias (cs i)) := by
  have e := h.backward (fun i k => bias ((cs i).drop k))
  apply Reads.congr (e ?_ ?_ ?_) (by intro i; simp)
  · intro i; simp [bias,encode]
  · intro i k
    exact Nat.le_trans (Nat.le_of_lt (bias_lt _)) (volume_drop ..)
  intro U T f a k idx ok acc
  have l := (h.view a).get idx ok
  exact (l.rad.add (l.base_read.mul acc)).congr fun i => by
    rw [List.drop_eq_getElem_cons (ok i)]; rfl

theorem key_read (h : Input S cs) (u : Read S x) (v : Read S y) (w : Read S z) :
    Reads S (fun i => key (cs i) (x i) (y i) (z i)) :=
  (((h.word_read u).add (h.word_read v)).add h.bias_read).sub (h.word_read w)

theorem offset_read (h : Input S cs) (v : Reads S j) :
    Reads S (fun i => offset (cs i) (j i)) := by
  have e := h.backward (fun i k => offset ((cs i).drop k) (j i / 4^k))
  apply Reads.congr (e ?_ ?_ ?_) (by intro i; simp)
  · intro i; simp [offset]
  · intro i k
    exact Nat.le_trans (Nat.le_of_lt (offset_lt _ _)) (volume_drop ..)
  intro U T f a k idx ok acc
  have l := (h.view a).get idx ok
  have size := (h.size.view a).le (b:=k) fun i => Nat.le_of_lt (ok i)
  have digit := (v.view a).digit (.const _ 4) idx size
  exact ((l.choice digit).add (l.base_read.mul acc)).congr fun i => by
    rw [List.drop_eq_getElem_cons (ok i),offset,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem count_read (h : Input S cs) : Reads S (fun i => (offsets (cs i)).length) :=
  ((Reads.const S 4).power h.length h.size).congr fun _ => (offsets_length _).symm

end Input

end MSSC.FloorFilter.Packed
