import MSSC.ChunkReader

/-! A joint filter round with a fixed RAM program for both the shared
dense sweep and the buffered payments of all its split occurrences. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}
variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))
variable {I z y : Nat} {ls : List (Join.Label n)}

open Mixed
variable {root : Part n → Nat} {dense : Nat → Cmd}

def total (J : Nat) (dense : Nat → Cmd) (j : Nat) :=
  Cmd.seq (dense j) (scanJobs (localCmd j J))

theorem total_reader (hn : 1 ≤ n) (uniform : Uniform ps r K) (ne : ps ≠ []) (hk : k ≤ β)
    (bits : AxisK.digits n β (trialBits n β J)+4 ≤ W)
    (width : 2*n+2*t₀+L+7 ≤ W)
    (len : ps.length ≤ 2^L) (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (build : Packets ps β k f g h r K J H W T t₀ R v dense) :
    TotalReader β k f g h ps r K J H W T (total J dense) R v := by
  intro i hi V pos size bound m anc z o mod cap
  obtain ⟨u,l,d,roots,R',time,ev,z',o',mod',cap',same,fr,sub,table,make⟩ :=
    build i hi V pos size bound m anc z o mod (cap rfl)
  have fits := PayK.trial_fits (uniform.capacity_le ne) size
  obtain ⟨t,r',le,run,zero,one,out,limit,acc,keep⟩ :=
    reader ps hn uniform hk pos fits bits width len (fun y hy => small y hy i hi) bound table make
      u (fun _ _ => rfl) z' o' mod' (fun _ => cap')
  refine ⟨_,_,Nat.le_trans (Nat.add_le_add_left le _) time,ev.seq run,zero,one,out,limit,
    acc.trans same,fr.trans ?_⟩
  intro j hj
  rcases hj with h | h
  · exact keep j (.inl (sub j h))
  · exact keep j (.inr h)

def program (J : Nat) (dense : Nat → Cmd) :=
  ScoreK.round J (total J dense) moving

theorem selection_eval (posN : 1 ≤ n) (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) v d
      (Joint.common (genuine β k f g h ps r K :: movers β k f g h ps J))
      (J+1) (genuine β k f g h ps r K).cap)
    (table : Directory (Exact.stable R) v H W d (ps.map root))
    (stored : Tables ps β k f g h (trialBits n β J) J H W (Exact.stable R) v root)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (build : Packets ps β k f g h r K J H W T t₀ (Exact.stable R) v dense)
    (width : scoreWidth n β J (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = K) :
    ∃ u l, l ≤ roundCost n β J (n+β+7) K T ∧ Eval H W (program J dense) v u l ∧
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
    (total_reader ps posN uniform ne ok.1 bits wide len smallMap build) _ width low far bound size
  intro i hi V pos fits
  exact moving_reader ps posN ok.1 pos fits bits hi len (fun p hp => smallMap p hp i hi)
    (by omega) table stored (budget i hi)

theorem packets_linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((program J dense).emit pc)) (start : At H W pc v state)
    (posN : 1 ≤ n) (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) v d
      (Joint.common (genuine β k f g h ps r K :: movers β k f g h ps J))
      (J+1) (genuine β k f g h ps r K).cap)
    (table : Directory (Exact.stable R) v H W d (ps.map root))
    (stored : Tables ps β k f g h (trialBits n β J) J H W (Exact.stable R) v root)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (build : Packets ps β k f g h r K J H W T t₀ (Exact.stable R) v dense)
    (width : scoreWidth n β J (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = K) :
    ∃ u l, let result := RAM.run prog state l
      At H W (pc+(program J dense).size) u result ∧
      l ≤ roundCost n β J (n+β+7) K T ∧ Exact.Preserve (Exact.stable R) v u ∧
      0 < u 60 ∧ u 60 = (factors β k f g h ps r K J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (u 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  obtain ⟨u,l,time,ev,fr,pos,answer,half⟩ :=
    selection_eval ps posN ok uniform ne hj len smallMap fixed table stored budget build width
      low far bound size
  obtain ⟨done,elapsed,mem⟩ := ev.cost code start
  exact ⟨_,_,done,time,fr,pos,answer,half,elapsed,mem⟩

end MSSC.RAM.Flow.ChunkK
