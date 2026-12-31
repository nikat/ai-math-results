import MSSC.ReplayBody

/-! A fixed loop with an explicit RAM counter, including the last
test and all back jumps. Updating the sheet data in the specification
changes neither the command nor the required resource envelope. -/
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

def loop (J : Nat) (emit tally : Cmd) := Cmd.loop 10 2 (body Z J emit tally)

theorem loop_eval {i : Nat}
    (ok : InRange β k h) (hj : 0 < J) (same : Z.T = L.T) (hs : 2 ≤ s)
    (npos : 3 ≤ n)
    (ops : Operations Z β k f g h emit tally Inv T a H W F G)
    (high : a ≤ H) (last : Addr H W (135*2^n))
    (fit : P.Fits Z β T a W) (data : rd m) (st : Inv P zs m)
    (reg : m 10 = i) (ctr : m (slot n) = i) (le : i ≤ rounds n) :
    let trials := retryParts β k f g h ρ cap J P.ps i
    ∃ y l, l ≤ i*(F+T+G+10)+1 ∧ Eval H W (loop Z J emit tally) m y l ∧
      rd y ∧ y (slot n) = 0 ∧
      Inv (P.after trials) (zs ++ (MSSC.Cells.passes trials (active P.ps)).1) y := by
  have pos := Nat.two_pow_pos n
  have reg₁₀ := last.down (j:=10) (by omega)
  induction i generalizing P zs m with
  | zero =>
    refine ⟨m,1,by omega,.done reg₁₀ (by omega),data,by omega,?_⟩
    simpa only [retryParts,Task.after,List.foldl_nil,MSSC.Cells.passes,List.append_nil] using st
  | succ i ih =>
    let t := P.chosen β k f g h
    obtain ⟨y,l,time,ev,reg',ctr',z,data',st'⟩ :=
      body_eval Z ok hj same hs npos ops high last fit data st ctr le
    obtain ⟨u,j,time',ev',data'',endAt,st''⟩ :=
      ih (Task.Fits.update t Z fit) data' st' reg' ctr' (by omega)
    refine ⟨u,1+l+1+j,?_,.again reg₁₀ (by omega) ev (last.down (by omega)) (by omega) ev',
      data'',endAt,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [retryParts,MSSC.Cells.passes,pending_active,←List.append_assoc]
      exact st''

end MSSC.RAM.Flow.ReplayK
