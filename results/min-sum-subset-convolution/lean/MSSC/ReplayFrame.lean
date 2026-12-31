import MSSC.ReplayTask

/-! The loaded program leaves two intervals untouched. The first
contains the input axes. The second, above the initial peak, can
carry the task state across every selection in a retry loop. -/
namespace MSSC.RAM.Flow.ReplayK
open ArchiveK SpliceK Covering Covering.Bundle Mixed LetterK MosaicK
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T d a b : Nat}
    {L : Spec s r} {ρ : Roles} {f g h : Table n} {v m : Mem} {R : Cut n → Int}

theorem beyond {c : Cmd} {j l : Nat} (ev : Eval H W c v m l) (hj : H ≤ j) : m j = v j := by
  have off (x : Mem) {i : Nat} (d : Addr H W i) (b : Int) :
      write x i b j = x j := write_other (by have := d.high; omega) _ _
  induction ev with
  | skip => rfl
  | op action =>
    cases action with
    | literal dst _ | binary _ dst _ _ _ | load dst _ _ _ | store _ _ dst _ => exact off _ dst _
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | thenPos _ _ _ _ _ ih | elseNonpos _ _ _ ih => exact ih
  | done => rfl
  | again _ _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

namespace Task
variable (P : Task n K w J L ρ cap)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)

local notation "A₁" => keyedPlan fieldTag P.ps (Layout.d n) J (ChunkK.space J)
local notation "G₁" => keyedGen fieldTag P.ps (Layout.d n) J
local notation "rd" => AxisK.Prepared β k (trialBits n β J) f g h ρ

def product (β k : Nat) (f g h : Table n) :=
  (Covering.Bundle.factors β k f g h P.ps ρ cap J).prod

def chosen (β k : Nat) (f g h : Table n) :=
  ExactFilter.trial (residual β f g k h) (P.product β k f g h)

def Image (β : Nat) (m : Mem) :=
  Packed Z P.sheets P.ps β cap A₁ G₁ m

def Retained (a : Nat) (v m : Mem) (n : Nat) : Prop :=
  ∀ j, axisKept n j ∨ a ≤ j → m j = v j

theorem select
    (ok : InRange β k h) (hj : 0 < J) (same : Z.T = L.T) (hs : 2 ≤ s)
    (npos : 3 ≤ n)
    (fit : P.Fits Z β T a W) (high : a ≤ H)
    (data : rd v) (packed : P.Image Z β v) :
    ∃ u l, l ≤ T ∧ Eval H W (SpliceK.program Z J) v u l ∧
      rd u ∧ Retained a v u n ∧ u 60 = ↑(P.product β k f g h) ∧
      2*keyCount (P.update (P.chosen β k f g h)).ps ≤ keyCount P.ps := by
  obtain ⟨u,l,time,ev,fr,_,ans,half⟩ :=
    keyed_eval Z P.sheets P.ps β cap ok P.uniform hj same hs P.parts P.small P.ne npos P.nd
      data packed
  rw [ans,Int.toNat_natCast] at half
  refine ⟨u,l,Nat.le_trans time fit.time,ev.mono (Nat.le_trans fit.high high) fit.bits,
    prepared_transfer (by omega) data fr,?_,ans,keyCount_half P.ps _ half⟩
  rintro j (axis | hi)
  · exact fr j axis
  · exact beyond ev (Nat.le_trans fit.high hi)

end Task

end MSSC.RAM.Flow.ReplayK
