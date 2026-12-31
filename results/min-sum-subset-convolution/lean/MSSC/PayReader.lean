import MSSC.PayPrepare

/-! Supply the reader using the mask table and bare open labels. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


open ScoreK

def Supplies (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V)
    (J H W T : Nat) (c : Cmd) (v : Mem) (b d : Nat) :=
  let P := original s F opened maps β k f g h
  let R := Exact.stable (familyRegion s b d J)
  ∀ m, Anchor R v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 55 = P.cap →
    ∃ u l a x r q p ls zs, l + prepareCost n (2^(maps i).bits) ls.length + cost s F opened maps β k f g h i V ≤ T ∧ Eval H W c m u l ∧
      Source s F opened maps β k f g h i pos H W a x r q p u ls zs ∧
      b ≤ a ∧ r ≤ d-offset (J-1)-3 ∧
      a+12*(ls.length+zs.length)+2*zs.length ≤ d-offset (J-1)-3 ∧
      u 55 = P.cap ∧ u 54 = m 54 ∧ Frame R m u

theorem supplies_prepares {pos : 0 < V} (width : 2*n+2*(maps i).bits+7 ≤ W)
    (make : Supplies s F opened maps β k f g h i pos J H W T c v b d) :
    Prepares s F opened maps β k f g h i pos J H W T (.seq c prepare) v b d := by
  intro m anc z one mod size
  obtain ⟨u,l,a,x,r,q,p,ls,zs,time,init,rd,left,top,right,cap,same,fr⟩ := make m anc z one mod size
  obtain ⟨t,run,out,keep⟩ := prepare_eval s F opened maps width rd
  have lo := rd.lo
  refine ⟨_,_,a,q,p,ls,zs,time,init.seq run,out,left,right,
    (keep 55 (by decide) (by omega)).trans cap,(keep 54 (by decide) (by omega)).trans same,?_⟩
  intro j hj
  refine Eq.trans (keep j ?_ ?_) (fr j hj)
  · rcases hj with h | h
    · exact h.1.1.1.1
    · unfold QuotaK.retained; omega
  · rcases hj with h | h
    · have := h.1.2.1
      omega
    · omega

def MaskStages (β k : Nat) (f g h : Table n) (J H W T : Nat) (make : Nat → Cmd)
    (v : Mem) (b d : Nat) :=
  let K := s.capacity F
  let w := bitWidth J K
  ∀ i, i < J → ∀ V, ∀ pos : 0 < V,
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    (2^w)^(i+1)*ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap →
    Supplies s F opened maps β k f g h i pos J H W T (make (J-1-i)) v b d

theorem mask_genuine {make : Nat → Cmd} (whole : s.Whole F)
    (width : ∀ i < J, 2*n+2*(maps i).bits+7 ≤ W)
    (build : MaskStages s F opened maps β k f g h J H W T make v b d) :
    GenuineReader s F opened maps β k f g h J H W T (fun j => .seq (.seq (make j) prepare) settle) v b d := by
  apply sparse_genuine s F opened maps whole width
  intro i hi M pos le cap
  exact supplies_prepares s F opened maps (width i hi) (build i hi M pos le cap)

end MSSC.RAM.Flow.CellSumK
