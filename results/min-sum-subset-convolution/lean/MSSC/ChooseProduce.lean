import MSSC.ChoosePrepare
import MSSC.ChooseLabels

/-! Interface for one compact description and the resulting tape of
labels. Neither the length of that tape nor any binomial coefficients
are supplied by the caller. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b c d u : Nat} {m t : Mem} {side : Bool}

structure Desc (n : Nat) where
  fst : Index n
  snd : Index n
  parts : List (Part n)

def Desc.pieces (x : Desc n) := x.parts.map Part.piece
def Desc.num (x : Desc n) := volume x.pieces
def Desc.list (x : Desc n) (side : Bool) := labels side x.fst x.snd x.parts
def Desc.span (x : Desc n) := cells x.pieces
def Desc.cost (x : Desc n) := overhead x.pieces + 9 + x.num*(price x.pieces+14)

theorem Desc.length (x : Desc n) (side : Bool) : (x.list side).length = x.num :=
  labels_length side _ _ _

structure Desc.Good (x : Desc n) (side : Bool) : Prop where
  nd : (coordinates x.parts).Nodup
  clear : Clear side x.fst x.snd x.parts
  allowed : ∀ p ∈ x.pieces, p.need ≤ n+1

variable {x y : Desc n}

theorem Desc.Good.bound (h : x.Good side) : x.num ≤ 2^n := parts_volume_le h.nd

def produce (side : Bool) := Cmd.seq (prepare side) (generate side)

theorem produce_eval (good : x.Good side)
    (h : Setup m a b x.fst.val x.snd.val x.pieces.length) (src : Spec m a x.pieces)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (sep : a+x.span ≤ b) (far : Addr H W (b+2*x.num)) :
    ∃ t l, l ≤ x.cost ∧ Eval H W (produce side) m t l ∧
      t 2 = 0 ∧ t 23 = ↑(b+2*x.num : Nat) ∧
      t (slot side) = b ∧ t (slot side+1) = x.num ∧ GatherK.LabelsAt t b (x.list side) ∧
      (∀ j, kept side j → j < a ∨ a+x.span ≤ j → j < b ∨ b+2*x.num ≤ j → t j = m j) := by
  have size := parts_width_le good.nd
  have sum := parts_mass_lt good.nd
  have hi : 80 ≤ b := by omega
  have last := far.down (j:=a+cells x.pieces) (by change a+x.span ≤ _; omega)
  obtain ⟨s,l,time,ev,state,tape,ptr,num,fr⟩ := prepare_eval side h src size good.allowed
    bits lo last far
  obtain ⟨t,k,cost,run,dst,out,keep⟩ := generate_all side state tape size
    (Nat.le_of_lt sum) (Nat.le_of_lt x.fst.isLt) (Nat.le_of_lt x.snd.isLt) (by omega)
    lo last hi far (.inl sep)
  have limits := slot_bounds side
  refine ⟨_,_,?_,ev.seq run,(keep _ (by decide) (by omega)).trans state.zero,dst,
    (keep _ (by unfold safe; omega) (by omega)).trans ptr,
    (keep _ (by unfold safe; omega) (by omega)).trans num,?_,?_⟩
  · unfold Desc.cost Desc.num; omega
  · unfold GatherK.LabelsAt Desc.list
    rw [labels_entries good.nd good.clear]
    exact out
  · intro j hj ha hb
    exact (keep j (by unfold kept at hj; unfold safe; omega) hb).trans (fr j hj ha)

end MSSC.RAM.Flow.QuotaK
