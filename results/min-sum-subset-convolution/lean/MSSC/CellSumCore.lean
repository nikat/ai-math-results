import MSSC.CellSumInput

/-! Supply the genuine reader from the weighted dense sum, one
payment per open cell and the signed reports of the stage. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


open ScoreK

def Prepares (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V)
    (J H W T : Nat) (c : Cmd) (v : Mem) (b d : Nat) :=
  let P := original s F opened maps β k f g h
  let R := Exact.stable (familyRegion s b d J)
  ∀ m, Anchor R v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 55 = P.cap →
    ∃ u l a q p ls zs, l + cost s F opened maps β k f g h i V ≤ T ∧ Eval H W c m u l ∧
      Input s F opened maps β k f g h i pos H W a q p u ls zs ∧
      b ≤ a ∧ a+12*(ls.length+zs.length)+2*zs.length ≤ d-offset (J-1)-3 ∧
      u 55 = P.cap ∧ u 54 = m 54 ∧ Frame R m u

theorem sparse_reader (whole : s.Whole F) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (make : Prepares s F opened maps β k f g h i pos J H W T c v b d) :
    Reader (.seq c settle) true (original s F opened maps β k f g h)
      V H W T (Exact.stable (familyRegion s b d J)) v := by
  intro m anc z one mod size
  obtain ⟨u,l,a,q,p,ls,zs,time,init,rd,left,right,cap,same,fr⟩ := make m anc z one mod (size rfl)
  obtain ⟨t,r,le,run,zero,unit,ans,keep⟩ := corrected s F opened maps whole pos width rd
  have lo := rd.lo
  refine ⟨_,_,Nat.le_trans (Nat.add_le_add_left le _) time,init.seq run,zero,unit,ans,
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

def SparseStages (β k : Nat) (f g h : Table n) (J H W T : Nat) (make : Nat → Cmd)
    (v : Mem) (b d : Nat) :=
  let K := s.capacity F
  let w := bitWidth J K
  ∀ i, i < J → ∀ V, ∀ pos : 0 < V,
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    (2^w)^(i+1)*ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap →
    Prepares s F opened maps β k f g h i pos J H W T (make (J-1-i)) v b d

theorem sparse_genuine {make : Nat → Cmd} (whole : s.Whole F)
    (width : ∀ i < J, 2*n+2*(maps i).bits+7 ≤ W)
    (build : SparseStages s F opened maps β k f g h J H W T make v b d) :
    GenuineReader s F opened maps β k f g h J H W T (fun j => .seq (make j) settle) v b d := by
  intro i hi M pos le cap
  exact sparse_reader s F opened maps whole pos (width i hi) (build i hi M pos le cap)

end MSSC.RAM.Flow.CellSumK
