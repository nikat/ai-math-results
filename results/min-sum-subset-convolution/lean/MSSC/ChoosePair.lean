import MSSC.GatherFrame
import MSSC.ChooseProduce

/-! Sequential generation of the two tapes in adjacent intervals.
The second output address is the final cursor of the first scan. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b c d u : Nat} {m t : Mem} {side : Bool}

variable {x y : Desc n}

structure PairInput (m : Mem) (a c b d : Nat) (x y : Desc n) : Prop where
  first : Setup m a b x.fst.val x.snd.val x.pieces.length
  secondA : m 6 = y.fst.val
  secondB : m 7 = y.snd.val
  right : m 29 = c
  len : m 31 = y.pieces.length
  raw : m 28 = d
  leftTape : Spec m a x.pieces
  rightTape : Spec m c y.pieces

def retained (i : Nat) := i < 2 ∨ i = 8 ∨ i = 9 ∨ i = 32 ∨
  40 ≤ i ∧ i ≤ 43 ∨ i = 46 ∨ 49 ≤ i

instance (i : Nat) : Decidable (retained i) := by unfold retained; infer_instance

def pair := Cmd.seq (produce true) (.seq switch (produce false))

theorem pair_eval (hx : x.Good true) (hy : y.Good false) (h : PairInput m a c b d x y)
    (bits : 2*n+7 ≤ W) (lo : 80 ≤ a) (mid : a+x.span ≤ c) (sep : c+y.span ≤ b)
    (room : b+2*(x.num+y.num) ≤ d) (last : Addr H W d) :
    ∃ t l, l ≤ x.cost+y.cost+4 ∧ Eval H W pair m t l ∧
      GatherK.Input t b d (b+2*x.num) (x.list true) (y.list false) ∧
      (∀ i, retained i → i < a ∨ b+2*(x.num+y.num) ≤ i → t i = m i) := by
  obtain ⟨s,l,time,ev,z,dst,head,num,out,fr⟩ := produce_eval hx h.first h.leftTape
    bits lo (by omega) (last.down (by omega))
  have low (j : Nat) (hj : kept true j) (small : j < 80) := fr j hj (by omega) (by omega)
  have fit (v : Index n) : Data W (v.val : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by have := v.isLt; omega)) (by omega)
  obtain ⟨u,go,fst,snd,ptr,len,save⟩ := switch_eval
    ((low _ (by decide) (by decide)).trans h.secondA)
    ((low _ (by decide) (by decide)).trans h.secondB)
    ((low _ (by decide) (by decide)).trans h.right)
    ((low _ (by decide) (by decide)).trans h.len) z
    (last.down (by omega)) (fit _) (fit _) (last.down (by omega))
    (last.down (by unfold Desc.span cells at sep; omega))
  have setup : Setup u c (b+2*x.num) y.fst.val y.snd.val y.pieces.length :=
    ⟨fst,snd,(save _ (by decide) (by decide) (by decide) (by decide)).trans dst,ptr,len⟩
  have src : Spec u c y.pieces := by
    apply h.rightTape.change
    intro j hj top
    change j < c+y.span at top
    exact (save _ (by omega) (by omega) (by omega) (by omega)).trans
      (fr _ (by unfold kept; change (_ ∧ j ≠ 44 ∧ j ≠ 45); omega) (by omega) (by omega))
  obtain ⟨t,r,cost,run,_,_,second,nright,other,keep⟩ := produce_eval hy setup src
    bits (by omega) (by omega) (last.down (by omega))
  have same (i : Nat) (hi : i = 28 ∨ i = 44 ∨ i = 45 ∨ b ≤ i ∧ i < b+2*x.num) : t i = s i :=
    (keep i (by unfold kept; change (_ ∧ i ≠ 47 ∧ i ≠ 48); omega) (by omega) (by omega)).trans
      (save _ (by omega) (by omega) (by omega) (by omega))
  refine ⟨_,_,by omega,ev.seq (go.seq run),⟨?_,?_,?_,second,?_,?_,other⟩,?_⟩
  · exact (same _ (by omega)).trans ((low _ (by decide) (by decide)).trans h.raw)
  · exact (same _ (by omega)).trans head
  · rw [Desc.length]; exact (same _ (by omega)).trans num
  · rw [Desc.length]; exact nright
  · exact out.change (fun i hi top => same i (by rw [Desc.length] at top; omega))
  · intro i hi away
    unfold retained at hi
    exact (keep i (by unfold kept; change (_ ∧ i ≠ 47 ∧ i ≠ 48); omega)
        (by omega) (by omega)).trans
      ((save _ (by omega) (by omega) (by omega) (by omega)).trans
        (fr _ (by unfold kept; change (_ ∧ i ≠ 44 ∧ i ≠ 45); omega) (by omega) (by omega)))

end MSSC.RAM.Flow.QuotaK
