import MSSC.ScoreRound
import MSSC.ScorePinned
import MSSC.ScoreBounds

/-! A full filter round uses the moving maps stored in the shared
input. The only remaining per-pool code parameter counts genuine cuts
of the active cells. -/
namespace MSSC.RAM.Flow.ScoreK
open Covering Covering.Tier Mixed Joint ExactFilter

variable {n β k Q' b d H W T J t : Nat} {f g h : Table n} {v : Mem} {a : Nat → Nat}
  {c : Nat → Cmd} (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
  (maps : Nat → MapSpec n)

def GenuineReader (β k : Nat) (f g h : Table n) (J H W T : Nat) (c : Nat → Cmd) (v : Mem)
    (b d : Nat) :=
  let K := s.capacity F
  let w := bitWidth J K
  ∀ i, i < J → ∀ V, 0 < V →
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    (2^w)^(i+1)*ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap →
    Reader (c (J-1-i)) true (genuine (shiftedInputForm β f g k h s.r)
      (s.capacity F) (s.active F opened maps)) V H W T
        (Exact.stable (familyRegion s b d J)) v

theorem accepted_readers (first : GenuineReader s F opened maps β k f g h J H W T c v b d) :
    Accepted c J (n+β+7) (J+1) (2^bitWidth J (s.capacity F)) H W T
      (Exact.stable (familyRegion s b d J)) v
      (genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps))
      (s.movers F opened maps β k f g h J) := by
  rw [← s.remaining_zero]
  suffices aux : ∀ i r, i+r=J →
      Accepted c J (n+β+7) (J+1) (2^bitWidth J (s.capacity F)) H W T
        (Exact.stable (familyRegion s b d J)) v
        (genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps))
        (s.remaining F opened maps β k f g h i r) from aux 0 J (by omega)
  intro i r
  induction r generalizing i with
  | zero => intro _; rw [Plan.remaining,List.range_zero,List.map_nil]; trivial
  | succ r ih =>
    intro eq
    rw [s.remaining_cons,Accepted]
    refine ⟨?_,ih (i+1) (by omega)⟩
    have len : (s.remaining F opened maps β k f g h (i+1) r).length = r := by
      rw [Plan.remaining,List.length_map,List.length_range]
    rw [len,show J-r=i+1 by omega]
    intro V pos le cap
    have bound := partial_size (s.capacity_le F) (β:=β) (B:=n+β+7)
      (by omega) (by omega : i+1 ≤ J)
    rw [← show J-1-i=r by omega]
    exact first i (by omega) V pos (Nat.le_trans le bound)
      (by rw [s.stage_answer F opened maps i]; exact cap)

def program (J : Nat) (c : Nat → Cmd) := round J c fetch

theorem plan_eval (ok : InRange β k h) (whole : s.Whole F) (hj : 0 < J)
    (small : ∀ i < J, (maps i).bits ≤ t)
    (sh : ShiftK.Shared s β k (trialBits n β J) Q' f g h v d)
    (store : Stored s F opened maps β k (trialBits n β J) f g h J W T v a b d)
    (space : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1)-3)
    (width : scoreWidth n β J (t+2*n) ≤ W) (far : Addr H W (KeyK.within s d))
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = s.capacity F)
    (den : v (d-4) = s.scanDen F opened maps β k f g h J)
    (allow : v (d-5) = ↑(J+1 : Nat))
    (cap : v (d-6) = ↑(s.capacity F*(s.active F opened maps).length : Nat))
    (first : GenuineReader s F opened maps β k f g h J H W T c v b d) :
    ∃ m l, l ≤ roundCost n β J (n+β+7) (s.capacity F) T ∧ Eval H W (program J c) v m l ∧
      Exact.Preserve (Exact.stable (familyRegion s b d J)) v m ∧
      0 < m 60 ∧ m 60 = (s.scanFactors F opened maps β k f g h J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (m 60).toNat)
        (s.active F opened maps) ≤ (s.active F opened maps).length := by
  have bits : AxisK.digits n β (trialBits n β J)+4 ≤ W := by
    unfold scoreWidth Exact.filterWidth at width
    unfold AxisK.digits
    unfold trialBits at width ⊢
    omega
  have jobs := pinned_readers s F opened maps sh store ok.1 bits far space
  rw [s.scanDen_eq] at den
  have fixed := pinned_fixed s F opened maps sh store space hj den allow cap
  have lo : 100 ≤ d := by
    have low : 135 ≤ 135*2^n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    apply Nat.le_trans (by decide : 100 ≤ 135)
    apply Nat.le_trans low
    apply Nat.le_trans (store.low 0 hj)
    apply Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (store.mid 0 hj))
    apply Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (space 0 hj))
    exact Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
  rw [s.scanFactors_eq]
  exact round_eval (shiftedInputForm β f g k h s.r) (s.ready F opened maps β k f g h ok whole hj)
    (s.capacity_le F) (by omega) fixed
    (pool_caps_tight s F opened maps β k f g h whole small)
    (accepted_readers s F opened maps first) jobs width lo
    (far.down (by rw [KeyK.within_eq]; omega)) bound size


theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program J c).emit pc)) (start : At H W pc v state)
    (ok : InRange β k h) (whole : s.Whole F) (hj : 0 < J)
    (small : ∀ i < J, (maps i).bits ≤ t)
    (sh : ShiftK.Shared s β k (trialBits n β J) Q' f g h v d)
    (store : Stored s F opened maps β k (trialBits n β J) f g h J W T v a b d)
    (space : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1)-3)
    (width : scoreWidth n β J (t+2*n) ≤ W) (far : Addr H W (KeyK.within s d))
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = s.capacity F)
    (den : v (d-4) = s.scanDen F opened maps β k f g h J)
    (allow : v (d-5) = ↑(J+1 : Nat))
    (cap : v (d-6) = ↑(s.capacity F*(s.active F opened maps).length : Nat))
    (first : GenuineReader s F opened maps β k f g h J H W T c v b d) :
    ∃ m l, let result := RAM.run prog state l
      At H W (pc+(program J c).size) m result ∧
      l ≤ roundCost n β J (n+β+7) (s.capacity F) T ∧
      Exact.Preserve (Exact.stable (familyRegion s b d J)) v m ∧
      0 < m 60 ∧ m 60 = (s.scanFactors F opened maps β k f g h J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (m 60).toNat)
        (s.active F opened maps) ≤ (s.active F opened maps).length ∧
      result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  obtain ⟨m,l,time,ev,fr,pos,answer,half⟩ :=
    plan_eval s F opened maps ok whole hj small sh store space width far bound size den allow cap first
  obtain ⟨done,elapsed,mem⟩ := ev.cost code start
  exact ⟨_,_,done,time,fr,pos,answer,half,elapsed,mem⟩

end MSSC.RAM.Flow.ScoreK
