import MSSC.BundleLocal
import MSSC.BundleRetry

/-! One common dense call per accepted candidate, followed by split
corrections. Moving counts are obtained directly from the directory. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle Mixed ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))


variable {root : Part n → Nat} {dense localCode : Nat → Cmd}

def Dense (β k : Nat) (f g h : Table n) (r : Roles) (K J H W T t₀ : Nat)
    (R : Nat → Prop) (v : Mem) (dense localCode : Nat → Cmd) :=
  let q := trialBits n β J
  let w := bitWidth J K
  let P := genuine β k f g h ps r K
  ∀ i, i < J → ∀ V, 0 < V →
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    let B := PayK.reportReserve J K i (pool β k f g h ps i).cap
    count V (pool β k f g h ps i) ≤ B →
    ∀ m, Anchor R v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 55 = P.cap →
      ∃ u l d root price R',
        l + allowance ps price i (AxisK.digits n β q) t₀ B ≤ T ∧
        Eval H W (dense (J-1-i)) m u l ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 46 = V ∧
        u 55 = P.cap ∧ u 54 = m 54 ∧ Frame R m u ∧ (∀ j, R j → R' j) ∧
        Directory R' u H W d (ps.map root) ∧
        (∀ p ∈ ps, ∃ I, Assemble p β k f g h q i V B I H W R' u (root p) (price p) (localCode (J-1-i)))

def total (dense localCode : Nat → Cmd) (j : Nat) :=
  Cmd.seq (dense j) (scanJobs (.seq (localCode j) adjust))

theorem total_reader (uniform : Uniform ps r K) (ne : ps ≠ []) (hk : k ≤ β)
    (bits : AxisK.digits n β (trialBits n β J)+4 ≤ W)
    (width : 2*n+2*t₀+L+7 ≤ W)
    (len : ps.length ≤ 2^L) (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (build : Dense ps β k f g h r K J H W T t₀ R v dense localCode) :
    TotalReader β k f g h ps r K J H W T (total dense localCode) R v := by
  intro i hi V pos size bound m anc z o mod cap
  obtain ⟨u,l,d,roots,price,R',time,ev,z',o',mod',cap',same,fr,sub,table,make⟩ :=
    build i hi V pos size bound m anc z o mod (cap rfl)
  have fits := PayK.trial_fits (uniform.capacity_le ne) size
  obtain ⟨t,r',le,run,zero,one,out,limit,acc,keep⟩ :=
    true_reader ps uniform hk pos fits bits width len (fun y hy => small y hy i hi) bound table make
      (Nat.le_refl _) u (fun _ _ => rfl) z' o' mod' (fun _ => cap')
  refine ⟨_,_,Nat.le_trans (Nat.add_le_add_left le _) time,ev.seq run,zero,one,out,limit,
    acc.trans same,fr.trans ?_⟩
  intro j hj
  rcases hj with h | h
  · exact keep j (.inl (sub j h))
  · exact keep j (.inr h)

def program (J : Nat) (dense localCode : Nat → Cmd) :=
  ScoreK.round J (total dense localCode) moving

theorem program_eval (posN : 1 ≤ n) (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) v d
      (Joint.common (genuine β k f g h ps r K :: movers β k f g h ps J))
      (J+1) (genuine β k f g h ps r K).cap)
    (table : Directory (Exact.stable R) v H W d (ps.map root))
    (stored : Tables ps β k f g h (trialBits n β J) J H W (Exact.stable R) v root)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (build : Dense ps β k f g h r K J H W T t₀ (Exact.stable R) v dense localCode)
    (width : scoreWidth n β J (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = K) :
    ∃ u l, l ≤ roundCost n β J (n+β+7) K T ∧ Eval H W (program J dense localCode) v u l ∧
      Exact.Preserve (Exact.stable R) v u ∧ 0 < u 60 ∧
      u 60 = (factors β k f g h ps r K J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (u 60).toNat) (active ps) ≤
        (active ps).length := by
  have bits : AxisK.digits n β (trialBits n β J)+4 ≤ W := by
    unfold scoreWidth Exact.filterWidth at width
    unfold AxisK.digits
    unfold trialBits at width ⊢
    omega
  have wide : 2*n+2*t₀+L+7 ≤ W := by
    unfold scoreWidth Exact.filterWidth trialBits at width
    have := Nat.le_mul_of_pos_right (t₀+2*n+L) (by omega : 0 < J+1)
    omega
  apply shared_eval β k f g h ps ok uniform ne hj len smallMap fixed
    (total_reader ps uniform ne ok.1 bits wide len smallMap build) _ width low far bound size
  intro i hi V pos fits
  exact moving_reader ps posN ok.1 pos fits bits hi len (fun p hp => smallMap p hp i hi)
    (by omega) table stored (budget i hi)

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program J dense localCode).emit pc)) (start : At H W pc v state)
    (posN : 1 ≤ n) (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) v d
      (Joint.common (genuine β k f g h ps r K :: movers β k f g h ps J))
      (J+1) (genuine β k f g h ps r K).cap)
    (table : Directory (Exact.stable R) v H W d (ps.map root))
    (stored : Tables ps β k f g h (trialBits n β J) J H W (Exact.stable R) v root)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (build : Dense ps β k f g h r K J H W T t₀ (Exact.stable R) v dense localCode)
    (width : scoreWidth n β J (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = K) :
    ∃ u l, let result := RAM.run prog state l
      At H W (pc+(program J dense localCode).size) u result ∧
      l ≤ roundCost n β J (n+β+7) K T ∧ Exact.Preserve (Exact.stable R) v u ∧
      0 < u 60 ∧ u 60 = (factors β k f g h ps r K J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (u 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  obtain ⟨u,l,time,ev,fr,pos,answer,half⟩ :=
    program_eval ps posN ok uniform ne hj len smallMap fixed table stored budget build width
      low far bound size
  obtain ⟨done,elapsed,mem⟩ := ev.cost code start
  exact ⟨_,_,done,time,fr,pos,answer,half,elapsed,mem⟩

end MSSC.RAM.Flow.BundleK
