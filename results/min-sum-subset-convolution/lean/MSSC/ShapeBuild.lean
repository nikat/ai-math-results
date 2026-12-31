import MSSC.ShapeEnd
import MSSC.ShapeReset

/-! Start both flags, scan the source, then finish the description. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

variable {p : Part n} {ps : List (Part n)} {test : Part n → Nat}
  {over bad side : Bool}


def build (side : Bool) := Cmd.seq reset (.seq (loop side) («seal» side))

structure Setup (m : Mem) (a b N : Nat) (F C D : Index n) (bad : Bool) : Prop where
  free : m 4 = F.val
  base : m 5 = C.val
  extra : m 6 = D.val
  src : m 21 = a
  flag : m 22 = if bad then 1 else 0
  dst : m 25 = b
  count : m 26 = N

def stable (j : Nat) := j < 7 ∨ j = 8 ∨ j = 9 ∨ 27 < j

instance (j : Nat) : Decidable (stable j) := by unfold stable; infer_instance

theorem build_eval (side : Bool) (h : Setup m a b ps.length F C D bad)
    (src : Source m a test ps) (fit : ∀ p ∈ ps, Fits test p) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+span ps ≤ b) (large : n+1 ≤ b) (far : Addr H W (b+span ps+3)) :
    ∃ t l, l ≤ work ps+21 ∧ Eval H W (build side) m t l ∧
      t 2 = 0 ∧ t 26 = (desc side C F ps test D bad).length ∧
      QuotaK.Spec t b ((desc side C F ps test D bad).map Part.piece) ∧
      (∀ j, stable j → j ≠ 2 → j ≠ 3 → j < b ∨ b+span ps+3 ≤ j → t j = m j) := by
  have size : ps.length ≤ b := by unfold span at sep; omega
  obtain ⟨u,init,z,one,two,zero,num,fr⟩ :=
    reset_eval h.count (far.down (by omega)) (far.down (by omega))
  have low (j : Nat) (hj : j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 7 ∧ j ≠ 10 ∧ j ≠ 24) :=
    fr j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2
  have st : Cursor u a b ps.length F C D false bad :=
    ⟨z,one,two,(low _ (by decide)).trans h.free,(low _ (by decide)).trans h.base,
      (low _ (by decide)).trans h.extra,zero,(low _ (by decide)).trans h.flag,num,
      (low _ (by decide)).trans h.src,(low _ (by decide)).trans h.dst⟩
  have input := src.change (t:=u) (fun j hj _ => low _ (by omega))
  obtain ⟨v,l,time,ev,state,tape,keep⟩ :=
    loop_eval side st input fit bits lo sep large (far.down (by omega))
  rw [Bool.false_or] at state
  have len := cells_le F C ps
  have ct : v 26 = ps.length :=
    (keep _ (by decide) (by omega)).trans ((low _ (by decide)).trans h.count)
  obtain ⟨t,d,bound,run,out,cap,last⟩ := seal_eval side state.zero state.one
    state.error state.flag state.dst ct (by omega) (far.down (by omega)) (far.down (by omega))
  refine ⟨_,_,by omega,init.seq (ev.seq run),
    (last _ (by decide) (by decide) (by omega) (by omega)).trans state.zero,?_,?_,?_⟩
  · rw [desc_length]
    exact out
  · exact desc_spec (tape.change (fun j hj top =>
      last _ (by omega) (by omega) (by omega) (by omega))) cap
  · intro j hj ne2 ne3 away
    unfold stable at hj
    exact (last j (by omega) (by omega) (by omega) (by omega)).trans
      ((keep _ (by unfold common; omega) (by omega)).trans (low _ (by omega)))

end MSSC.RAM.Flow.ShapeK
