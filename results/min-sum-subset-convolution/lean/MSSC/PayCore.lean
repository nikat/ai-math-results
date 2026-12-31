import MSSC.PayGenerate

/-! An accepted trial requires a dense sum and the open labels.
The fixed suffix performs all report generation and correction. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier Mixed ExactFilter CellSumK

variable {n β k J q i V H W T d b a B : Nat} {f g h : Table n} {v m : Mem}
    {c : Cmd} {ls : List (Join.Label n)}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)

open ScoreK

theorem trial_fits {K e : Nat} (hk : K ≤ 2^n)
    (le : V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 e)) : V ≤ 2^trialBits n β J := by
  have log : K.log2 ≤ n := by
    by_cases zero : K = 0
    · simp [zero]
    · have pos := Nat.two_pow_pos n
      exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (by rw [Nat.pow_succ]; omega))
  apply Nat.le_trans le
  rw [trialBits,Nat.pow_add 2 _ n,Nat.mul_comm (24*J+1),Nat.pow_mul 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n+β+2))) _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (Nat.min_le_left ..) log))

def DenseStages (β k : Nat) (f g h : Table n) (J H W T : Nat) (make : Nat → Cmd)
    (v : Mem) (b d : Nat) :=
  let K := s.capacity F
  let w := bitWidth J K
  let P := original s F opened maps β k f g h
  let R := Exact.stable (familyRegion s b d J)
  let q := trialBits n β J
  ∀ i, i < J → ∀ V, 0 < V →
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    (2^w)^(i+1)*ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤
      (J+1)*(Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap →
    ∀ m, Anchor R v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 55 = P.cap →
      ∃ t l a ls, l+27+stageBudget s F opened maps β k f g h J i (AxisK.digits n β q) ≤ T ∧
        Eval H W (make (J-1-i)) m t l ∧
        Ready s F opened maps β k q f g h i V J H W b a d
          (stageReserve s F opened maps β k f g h J i) t ls ∧ t 54 = m 54 ∧ Frame R m t

def originalReader (make : Nat → Cmd) (j : Nat) :=
  Cmd.seq (.seq (.seq (make j) generate) prepare) settle

theorem dense_genuine {make : Nat → Cmd} (whole : s.Whole F) (hk : k ≤ β)
    (bits : AxisK.digits n β (trialBits n β J)+4 ≤ W)
    (width : ∀ i < J, 2*n+2*(maps i).bits+7 ≤ W)
    (build : DenseStages s F opened maps β k f g h J H W T make v b d) :
    GenuineReader s F opened maps β k f g h J H W T (originalReader make) v b d := by
  apply mask_genuine s F opened maps (make:=fun j => .seq (make j) generate) whole width
  intro i hi V pos le accepted m anc z one mod size
  obtain ⟨u,l,a,ls,time,run,ready,acc,keep⟩ :=
    build i hi V pos le accepted m anc z one mod size
  have count := accepted_reports s F opened maps β k f g h accepted
  have fits := trial_fits (s.capacity_le F) le
  obtain ⟨t,r,zs,work,ev,src,top,right,cap,same,save⟩ :=
    generate_eval s F opened maps whole hk pos fits bits (width i hi) count ready
  refine ⟨_,_,_,_,_,_,_,ls,zs,?_,run.seq ev,src,ready.beginAt,top,right,
    cap,same.trans acc,keep.trans save⟩
  have price := accepted_time s F opened maps β k f g h
    (AxisK.digits n β (trialBits n β J)) accepted
  rw [ready.keys.length_eq,labels]
  omega

variable {Q' t : Nat} {roots : Nat → Nat} {make : Nat → Cmd}

theorem round_eval (ok : InRange β k h) (whole : s.Whole F) (hj : 0 < J)
    (small : ∀ i < J, (maps i).bits ≤ t)
    (sh : ShiftK.Shared s β k (trialBits n β J) Q' f g h v d)
    (store : Stored s F opened maps β k (trialBits n β J) f g h J W T v roots b d)
    (space : ∀ i < J, b+2^(maps i).bits ≤ d-offset (J-1)-3)
    (width : scoreWidth n β J (t+2*n) ≤ W) (far : Addr H W (KeyK.within s d))
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = s.capacity F)
    (den : v (d-4) = s.scanDen F opened maps β k f g h J)
    (allow : v (d-5) = ↑(J+1 : Nat))
    (cap : v (d-6) = ↑(s.capacity F*(s.active F opened maps).length : Nat))
    (build : DenseStages s F opened maps β k f g h J H W T make v b d) :
    ∃ m l, l ≤ roundCost n β J (n+β+7) (s.capacity F) T ∧ Eval H W (program J (originalReader make)) v m l ∧
      Exact.Preserve (Exact.stable (familyRegion s b d J)) v m ∧
      0 < m 60 ∧ m 60 = (s.scanFactors F opened maps β k f g h J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (m 60).toNat)
        (s.active F opened maps) ≤ (s.active F opened maps).length := by
  have bits : AxisK.digits n β (trialBits n β J)+4 ≤ W := by
    unfold scoreWidth Exact.filterWidth at width
    unfold AxisK.digits
    unfold trialBits at width ⊢
    omega
  have wide (i : Nat) (hi : i < J) : 2*n+2*(maps i).bits+7 ≤ W := by
    have bound := small i hi
    unfold scoreWidth Exact.filterWidth trialBits at width
    have h₁ := Nat.le_mul_of_pos_right (t+2*n) (by omega : 0 < J+1)
    omega
  exact plan_eval s F opened maps ok whole hj small sh store space width far
    bound size den allow cap (dense_genuine s F opened maps whole ok.1 bits wide build)

end MSSC.RAM.Flow.PayK
