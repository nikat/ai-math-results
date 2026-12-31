import MSSC.ReplayFrame
import MSSC.ReplayCounter
import MSSC.ReplayAxes

/-! The retry body uses two callbacks. The producer prepares the
tape. The collector tests the chosen product, updates the open labels
and accumulates the closed groups. Neither callback chooses a modulus. -/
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

structure Operations (β k : Nat) (f g h : Table n) (emit tally : Cmd)
    (Inv : Task n K w J L ρ cap → MSSC.Cells.Groups (Cut n) → Mem → Prop)
    (T a H W F G : Nat) : Prop where
  frame : ∀ {Q zs m} {v : Mem}, Inv Q zs m →
    (∀ j, j ≠ 2 → j ≠ 4 → j ≠ 5 → j ≠ 10 → j ≠ slot n → v j = m j) → Inv Q zs v
  produce : ∀ {Q : Task n K w J L ρ cap} {zs m}, Q.Fits Z β T a W → Inv Q zs m →
    AxisK.Prepared β k (trialBits n β J) f g h ρ m →
    ∃ v l, l ≤ F ∧ Eval H W emit m v l ∧ AxisK.Prepared β k (trialBits n β J) f g h ρ v ∧
      v (slot n) = m (slot n) ∧ Q.Image Z β v ∧ Inv Q zs v
  collect : ∀ {Q : Task n K w J L ρ cap} {zs v u}, Q.Fits Z β T a W → Inv Q zs v → Q.Image Z β v →
    Task.Retained a v u n → AxisK.Prepared β k (trialBits n β J) f g h ρ u →
    u 60 = ↑(Q.product β k f g h) →
    ∃ x l, l ≤ G ∧ Eval H W tally u x l ∧ AxisK.Prepared β k (trialBits n β J) f g h ρ x ∧
      x (slot n) = u (slot n) ∧ Inv (Q.update (Q.chosen β k f g h))
        (zs ++ MSSC.Cells.closed (Q.chosen β k f g h) (active Q.ps)) x

def body (J : Nat) (emit tally : Cmd) :=
  Cmd.seq emit (.seq (SpliceK.program Z J) (.seq tally decCount))

theorem body_eval {i : Nat}
    (ok : InRange β k h) (hj : 0 < J) (same : Z.T = L.T) (hs : 2 ≤ s)
    (npos : 3 ≤ n)
    (ops : Operations Z β k f g h emit tally Inv T a H W F G)
    (high : a ≤ H) (last : Addr H W (135*2^n))
    (fit : P.Fits Z β T a W) (data : rd m) (st : Inv P zs m)
    (ctr : m (slot n) = ↑(i+1 : Nat)) (le : i+1 ≤ rounds n) :
    let t := P.chosen β k f g h
    ∃ y l, l ≤ F+T+G+8 ∧ Eval H W (body Z J emit tally) m y l ∧
      y 10 = i ∧ y (slot n) = i ∧ y 2 = 0 ∧ rd y ∧
      Inv (P.update t) (zs ++ MSSC.Cells.closed t (active P.ps)) y := by
  obtain ⟨v,l₁,time₁,ev₁,data₁,c₁,packed,st₁⟩ := ops.produce fit st data
  obtain ⟨u,l₂,time₂,ev₂,data₂,fr,ans,_⟩ := P.select Z ok hj same hs npos fit high data₁ packed
  obtain ⟨x,l₃,time₃,ev₃,data₃,c₃,st₃⟩ := ops.collect fit st₁ packed fr data₂ ans
  have count := c₃.trans ((fr _ (.inl (slot_kept npos))).trans (c₁.trans ctr))
  obtain ⟨y,ev₄,reg,save,z,data₄,frame⟩ := decCount_eval data₃ npos last count le
  exact ⟨y,l₁+(l₂+(l₃+8)),by omega,ev₁.seq (ev₂.seq (ev₃.seq ev₄)),reg,save,z,data₄,
    ops.frame st₃ frame⟩

end MSSC.RAM.Flow.ReplayK
