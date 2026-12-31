import MSSC.ReplayProgram

/-! Run all attempts for one task, starting with the arrays of the
scaling pass. The data production and settlement commands have separate
budgets. The selector and repetition code are fixed explicitly. -/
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

local notation "h₀" => AxisK.minima n m

def program (ρ : Roles) (J : Nat) (emit tally : Cmd) :=
  Cmd.seq (axes ρ J) (retryCmd Z J emit tally)

def work (n β F T G : Nat) := axesCost n β + retryTime n F T G

theorem program_eval
    (scaled : Scale.Scaled β k f g m) (hk : k ≤ β) (hj : 0 < J)
    (same : Z.T = L.T) (hs : 2 ≤ s) (npos : 3 ≤ n)
    (fit : P.Fits Z β T a W) (high : a ≤ H)
    (ops : Operations Z β k f g (h₀) emit tally Inv T a H W F G)
    (init : ∀ v, AxisK.Prepared β k (trialBits n β J) f g (h₀) ρ v →
      (∀ j, 135*2^n ≤ j → v j = m j) → Inv P [] v) :
    let trials := retryParts β k f g (h₀) ρ cap J P.ps (rounds n)
    ∃ y l, l ≤ work n β F T G ∧ Eval H W (program Z ρ J emit tally) m y l ∧
      AxisK.Prepared β k (trialBits n β J) f g (h₀) ρ y ∧
      active (P.after trials).ps = [] ∧ Inv (P.after trials) (MSSC.Cells.finish trials (active P.ps)) y := by
  obtain ⟨last,bits⟩ := Task.Fits.enough Z fit high
  have ok : InRange β k (h₀) := ⟨hk,AxisK.minima_bound scaled hk⟩
  obtain ⟨v,l,le,ev,prep,frame⟩ := axes_eval ρ J scaled hk last bits
  obtain ⟨y,j,time,run,out,_,done,result⟩ :=
    retry_eval Z ok hj same hs npos ops high last fit prep (init v prep frame)
  exact ⟨y,l+j,Nat.add_le_add le time,ev.seq run,out,done,result⟩

end MSSC.RAM.Flow.ReplayK
