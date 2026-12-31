import MSSC.StageAssemble

/-! A directory of raw packets suffices for a complete selection round.
No split-specific program is supplied by the dense calculation. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

open Mixed

variable {root : Part n → Nat} {dense : Nat → Cmd}

def budget (i d t₀ B : Nat) :=
  4*scanCosts ps i d + (95*n+40*t₀+140)*(keyCount ps+B+ps.length) + 9

def Packets (β k : Nat) (f g h : Table n) (r : Roles) (K J H W T t₀ : Nat)
    (R : Nat → Prop) (v : Mem) (dense : Nat → Cmd) :=
  let q := trialBits n β J
  let w := bitWidth J K
  let P := genuine β k f g h ps r K
  ∀ i, i < J → ∀ V, 0 < V →
    V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (w*(i+1))) →
    let B := PayK.reportReserve J K i (pool β k f g h ps i).cap
    count V (pool β k f g h ps i) ≤ B →
    ∀ m, Anchor R v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 55 = P.cap →
      ∃ u l d root R',
        l + budget ps i (AxisK.digits n β q) t₀ B ≤ T ∧
        Eval H W (dense (J-1-i)) m u l ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 46 = V ∧
        u 55 = P.cap ∧ u 54 = m 54 ∧ Frame R m u ∧ (∀ j, R j → R' j) ∧
        Directory R' u H W d (ps.map root) ∧
        (∀ p ∈ ps, ∃ a b z ls I, Seed p β k f g h q i V B (J-1-i) J I H W R' u (root p) a b z ls)

theorem dense_of_packets (hn : 1 ≤ n) (uniform : Uniform ps r K)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (width : 2*n+2*t₀+7 ≤ W)
    (build : Packets ps β k f g h r K J H W T t₀ R v dense) :
    Dense ps β k f g h r K J H W T t₀ R v dense (fun j => command j J) := by
  intro i hi V pos size B bound m anc z o mod cap
  obtain ⟨u,l,d,roots,R',time,run,z',o',mod',cap',same,fr,sub,table,make⟩ :=
    build i hi V pos size bound m anc z o mod cap
  refine ⟨u,l,d,roots,(fun p => cost p i),R',
    Nat.le_trans (Nat.add_le_add_left (allowance_le ..) _) time,
    run,z',o',mod',cap',same,fr,sub,table,?_⟩
  intro p hp
  obtain ⟨a,b,z,ls,I,seed⟩ := make p hp
  have := small p hp i hi
  exact ⟨I,assemble p hn (uniform _ hp).2.1 pos (by omega) seed⟩

def program (J : Nat) (dense : Nat → Cmd) :=
  BundleK.program J dense (fun j => command j J)

theorem linked {prog : Program} {pc : Nat} {state : State}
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
  apply BundleK.linked ps code start posN ok uniform ne hj len smallMap fixed table stored
    budget _ width low far bound size
  refine dense_of_packets ps posN uniform smallMap ?_ build
  unfold scoreWidth Exact.filterWidth trialBits at width
  have := Nat.le_mul_of_pos_right (t₀+2*n+L) (by omega : 0 < J+1)
  omega

end MSSC.RAM.Flow.StageK
