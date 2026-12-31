import MSSC.ReplayLoop

/-! Starting the fixed counter gives a uniform bound and removes
the mathematical fallback from the observable result. -/
namespace MSSC.RAM.Flow.ReplayK
open ArchiveK SpliceK Covering Covering.Bundle Mixed LetterK MosaicK
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T d a b : Nat}
    {L : Spec s r} {ρ : Roles} {f g h : Table n} {v m : Mem} {R : Cut n → Int}

variable
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)

variable {P : Task n K w J L ρ cap} {zs : MSSC.Cells.Groups (Cut n)}
    {emit tally : Cmd} {F G : Nat}
    {Inv : Task n K w J L ρ cap → MSSC.Cells.Groups (Cut n) → Mem → Prop}

local notation "rd" => AxisK.Prepared β k (trialBits n β J) f g h ρ

def retryCmd (J : Nat) (emit tally : Cmd) := Cmd.seq initCount (loop Z J emit tally)

def retryTime (n F T G : Nat) := rounds n*(F+T+G+10)+9

theorem retry_eval
    (ok : InRange β k h) (hj : 0 < J) (same : Z.T = L.T) (hs : 2 ≤ s)
    (npos : 3 ≤ n)
    (ops : Operations Z β k f g h emit tally Inv T a H W F G)
    (high : a ≤ H) (last : Addr H W (135*2^n))
    (fit : P.Fits Z β T a W) (data : rd m) (st : Inv P [] m) :
    let trials := retryParts β k f g h ρ cap J P.ps (rounds n)
    ∃ y l, l ≤ retryTime n F T G ∧ Eval H W (retryCmd Z J emit tally) m y l ∧
      rd y ∧ y (slot n) = 0 ∧ active (P.after trials).ps = [] ∧
      Inv (P.after trials) (MSSC.Cells.finish trials (active P.ps)) y := by
  obtain ⟨v,ev,reg,word,data',frame⟩ := initCount_eval data npos last
  have st' : Inv P [] v := ops.frame st (fun j _ => frame j)
  obtain ⟨u,l,time,ev',data'',zero,out⟩ :=
    loop_eval Z ok hj same hs npos ops high last fit data' st' reg word (Nat.le_refl _)
  obtain ⟨closed,done⟩ := complete β k f g h P.ps ok P.uniform P.ne hj P.nd
  refine ⟨u,8+l,by unfold retryTime; omega,ev.seq ev',data'',zero,?_,?_⟩
  · rw [Task.after_ps]
    exact closed
  · rw [done]
    exact out

theorem Task.Fits.enough (fit : P.Fits Z β T a W) (high : a ≤ H) :
    Addr H W (135*2^n) ∧ AxisK.digits n β (trialBits n β J)+4 ≤ W := by
  obtain ⟨last,bits⟩ := axes_space Z P.sheets P.ps β cap
  exact ⟨last.mono (Nat.le_trans fit.high high) fit.bits,Nat.le_trans bits fit.bits⟩

end MSSC.RAM.Flow.ReplayK
