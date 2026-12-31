import MSSC.SweepTrial

/-! Uniform dense program for all stages, candidates and batch counts.
The static write tapes and the per-batch stream producer remain inputs
to the implementation theorem. -/
namespace MSSC.RAM.Flow.SweepK
open Covering Covering.Bundle ExactFilter ScoreK BundleK CollectK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

open Mixed

variable {root : Part n → Nat} {body : Nat → Cmd}

def Pipeline (β k : Nat) (f g h : Table n) (K J H W T t₀ : Nat)
    (R : Nat → Prop) (v : Mem) (body : Nat → Cmd) :=
  let q := trialBits n β J
  let hbit := bitWidth J K
  ∀ i, i < J →
    let B := PayK.reportReserve J K i (pool β k f g h ps i).cap
    let j := J-1-i
    ∃ (δ : Type) (tasks : List δ), ∃ d x y a b ws U S w root base work labels,
      Layout ps β k f g h q i B j J H W d x y a b R v ws U S w root base work labels tasks.length ∧
      ∀ V, 0 < V → V ≤ (n+β+2)^(24*J+1)*2^(min K.log2 (hbit*(i+1))) →
        count V (pool β k f g h ps i) ≤ B →
        ∃ jobs cost, time ws tasks cost + StageK.budget ps i (AxisK.digits n β q) t₀ B ≤ T ∧
          ((tasks.flatMap jobs).map erase).Perm (allRequests ps id (slotOf base labels)
            (fun _ _ => 0) labels β k f g h i V) ∧
          Schedule (body j) H W x y V d (Avoid U (slots ps base labels)) w tasks jobs cost

def dense (body : Nat → Cmd) (j : Nat) := program j (body j)

theorem packets (hn : 1 ≤ n) (quiet : Quiet R) (uniform : Uniform ps r K)
    (small : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (width : 2*n+2*t₀+7 ≤ W)
    (build : Pipeline ps β k f g h K J H W T t₀ R v body) :
    StageK.Packets ps β k f g h r K J H W T t₀ R v (dense body) := by
  intro i hi V pos size B bound m anc z o mod cap
  obtain ⟨δ,tasks,d,x,y,a,b,ws,U,S,w,rt,base,work,labels,layout,rest⟩ := build i hi
  obtain ⟨jobs,cost,budget,cover,run⟩ := rest V pos size bound
  obtain ⟨t,l,time,ev,z',o',mod',cap',acc,frame,table,seeds⟩ :=
    program_eval ps hn pos quiet (fun p hp => (uniform p hp).2.1)
      (fun p hp => by have := small p hp i hi; omega) layout cover run anc z o mod
  exact ⟨t,l,d,rt,S,Nat.le_trans (Nat.add_le_add_right time _) budget,ev,z',o',mod',cap'.trans cap,acc,frame,layout.sub,table,seeds⟩

def round (J : Nat) (body : Nat → Cmd) := StageK.program J (dense body)

theorem linked {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((round J body).emit pc)) (start : At H W pc v state)
    (posN : 1 ≤ n) (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (fixed : Fixed (Exact.stable R) v d
      (Joint.common (genuine β k f g h ps r K :: movers β k f g h ps J))
      (J+1) (genuine β k f g h ps r K).cap)
    (table : Directory (Exact.stable R) v H W d (ps.map root))
    (stored : Tables ps β k f g h (trialBits n β J) J H W (Exact.stable R) v root)
    (budget : ∀ i < J, movingCost ps β (trialBits n β J) i ≤ T)
    (build : Pipeline ps β k f g h K J H W T t₀ (Exact.stable R) v body)
    (width : scoreWidth n β J (t₀+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : v 56 = ↑(n+β+7 : Nat)) (size : v 57 = K) :
    ∃ u l, let result := RAM.run prog state l
      At H W (pc+(round J body).size) u result ∧
      l ≤ roundCost n β J (n+β+7) K T ∧ Exact.Preserve (Exact.stable R) v u ∧
      0 < u 60 ∧ u 60 = (factors β k f g h ps r K J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (u 60).toNat) (active ps) ≤
        (active ps).length ∧ result.elapsed ≤ state.elapsed+l*W^2 ∧ RAM.space result ≤ H*W := by
  apply StageK.linked ps code start posN ok uniform ne hj len smallMap fixed table stored budget _ width
    low far bound size
  apply packets ps posN fixed.quiet uniform smallMap _ build
  unfold scoreWidth Exact.filterWidth trialBits at width
  have := Nat.le_mul_of_pos_right (t₀+2*n+L) (by omega : 0 < J+1)
  omega

end MSSC.RAM.Flow.SweepK
