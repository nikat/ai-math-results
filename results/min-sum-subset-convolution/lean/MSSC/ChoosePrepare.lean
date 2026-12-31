import MSSC.ChooseCounts
import MSSC.ChooseSwitch
import MSSC.ChooseList

/-! Record the interval to be gathered, then decode it. Both
intervals can reuse the same scratch registers. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C v w N A B : Nat} {m t : Mem}
  {ps : List Piece} {p : Piece}

def slot (side : Bool) := if side then 44 else 47

theorem slot_bounds (side : Bool) : 44 ≤ slot side ∧ slot side ≤ 47 := by
  cases side <;> decide

def markSide (side : Bool) := if side then markLeft else markRight

theorem markSide_eval (side : Bool) (ptr : m 23 = b) (len : m 24 = N) (zero : m 2 = 0)
    (regs : Addr H W 79) (hb : Addr H W b) (hn : Addr H W N) :
    ∃ t, Eval H W (markSide side) m t 2 ∧ t (slot side) = b ∧ t (slot side+1) = N ∧
      (∀ j, j ≠ slot side → j ≠ slot side+1 → t j = m j) := by
  cases side
  · exact markRight_eval ptr len zero regs hb hn
  · exact markLeft_eval ptr len zero regs hb hn

def prepare (side : Bool) := Cmd.seq initCounts (.seq counts (markSide side))

structure Setup (m : Mem) (a b A B N : Nat) : Prop where
  first : m 4 = A
  second : m 5 = B
  dest : m 23 = b
  ptr : m 25 = a
  len : m 26 = N

def kept (side : Bool) (j : Nat) :=
  (j < 2 ∨ 3 < j ∧ j < 11 ∨ 27 < j) ∧ j ≠ slot side ∧ j ≠ slot side+1

instance (side : Bool) (j : Nat) : Decidable (kept side j) := by unfold kept; infer_instance

theorem prepare_eval (side : Bool) (h : Setup m a b A B ps.length) (src : Spec m a ps)
    (size : width ps ≤ n) (allowed : ∀ p ∈ ps, p.need ≤ n+1)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+cells ps))
    (far : Addr H W (b+2*volume ps)) :
    ∃ t l, l ≤ overhead ps+8 ∧ Eval H W (prepare side) m t l ∧
      StateAt t a b A B ps.length 0 (volume ps) ∧ Input t a ps ∧
      t (slot side) = b ∧ t (slot side+1) = volume ps ∧
      (∀ j, kept side j → j < a ∨ a+cells ps ≤ j → t j = m j) := by
  have reg := last.down (j:=79) (by omega)
  obtain ⟨s,start,z,o,ptr,len,acc,rank,init⟩ := initCounts_eval h.ptr h.len reg
    (last.down (by omega)) (last.down (by unfold cells; omega))
  have ctrl : Progress s a ps.length 1 := ⟨z,o,ptr,len,acc⟩
  obtain ⟨u,l,time,ev,total,tape,fr⟩ := counts_eval ctrl
    (src.change (fun j hj _ => init j (by omega))) size allowed
    (by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) size) bits lo last
  rw [Nat.one_mul] at total
  have dst := (fr 23 (by decide) (by omega)).trans ((init _ (by decide)).trans h.dest)
  have zero := (fr 2 (by decide) (by omega)).trans z
  obtain ⟨t,run,base,num,save⟩ := markSide_eval side dst total zero reg
    (far.down (by omega)) (far.down (by omega))
  have limits := slot_bounds side
  have back (j : Nat) (hj : j ≤ 27) := save j (by omega) (by omega)
  have same (j : Nat) (hj : kept side j) (away : j < a ∨ a+cells ps ≤ j) : t j = m j := by
    unfold kept at hj
    exact (save j hj.2.1 hj.2.2).trans
      ((fr j (by unfold stable; omega) away).trans (init _ (by omega)))
  have aux (j : Nat) (hj : 25 ≤ j ∧ j ≤ 27) :=
    (back j hj.2).trans (fr j (by unfold stable; omega) (by omega))
  exact ⟨_,_,by omega,start.seq (ev.seq run),
    ⟨(back _ (by decide)).trans zero,
      (back _ (by decide)).trans ((fr _ (by decide) (by omega)).trans o),
      (same _ (by unfold kept; omega) (by omega)).trans h.first,
      (same _ (by unfold kept; omega) (by omega)).trans h.second,
      (back _ (by decide)).trans dst,(back _ (by decide)).trans total,
      (aux _ (by decide)).trans ((init _ (by decide)).trans h.ptr),
      (aux _ (by decide)).trans ((init _ (by decide)).trans h.len),
      (aux _ (by decide)).trans rank⟩,
    tape.change (fun j hj _ => save j (by omega) (by omega)),base,num,same⟩

end MSSC.RAM.Flow.QuotaK
