import MSSC.ChunkStages

/-! Instantiate the shared sweep at the trial modulus. The parameters
used for the relocation stay attached to the seed of the same split. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}
variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))
variable {I z y : Nat} {ls : List (Join.Label n)}

open Mixed

def Seeds (β k : Nat) (f g h : Table n) (q i V j J H W : Nat)
    (R : Nat → Prop) (v : Mem) (root : Part n → Nat) :=
  ∀ p ∈ ps, ∃ a b z ls I, StageK.Seed p β k f g h q i V 0 j J I H W R v (root p) a b z ls ∧
    PayK.reservedLimit n b (2^(p.maps i).bits) ls.length
      (storage n ls.length) ≤ root p-offset (I-1)-3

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
        l + (budget ps i (AxisK.digits n β q) t₀ B + 70*ps.length) ≤ T ∧
        Eval H W (dense (J-1-i)) m u l ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 46 = V ∧
        u 55 = P.cap ∧ u 54 = m 54 ∧ Frame R m u ∧ (∀ j, R j → R' j) ∧
        Directory R' u H W d (ps.map root) ∧
        Seeds ps β k f g h q i V (J-1-i) J H W R' u root

end MSSC.RAM.Flow.ChunkK

namespace MSSC.RAM.Flow.ChunkK
open MosaicK Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

open ExactFilter Mixed
variable {cap rounds T t₀ : Nat} {view : Mem} {ps : List (Part n)}
  (Z : Engine u v b c s r K J w digit)

theorem packets (hn : 3 ≤ n) (level : k ≤ β) (quiet : ScoreK.Quiet R)
    (uniform : Uniform ps ρ cap) (ne : ps ≠ [])
    (bits : AxisK.digits n β (ScoreK.trialBits n β rounds)+4 ≤ W)
    (width : ∀ p ∈ ps, ∀ i < rounds, 2*n+2*(p.maps i).bits+7 ≤ W)
    (ready : stages Z ps β k f g h ρ cap rounds H W T t₀ R view) :
    Packets ps β k f g h ρ cap rounds H W T t₀ R view (SweepK.dense fun _ => Z.body) := by
  intro i hi V pos size B _ m anc z o mod capM
  obtain ⟨tasks,d,x,a,b,ws,U,S,st,root,pt,work,keys,dir,
    layout,axes,keep,part,valid,cost⟩ := ready i hi
  let jobs := fun P : Batch n u v _ c s w K => P.jobs Z (slotOf pt keys) β k f g h i V
  let price := fun P : Batch n u v _ c s w K =>
    P.charge Z (24*rounds+1) n β (min cap.log2 (bitWidth rounds cap*(i+1)))
  have perm := SweepK.cover_perm tasks jobs Batch.parts (fun P => P.rows Z)
    Batch.labels ps keys id (slotOf pt keys) β k f g h i V part (fun _ _ => .refl _)
  have correct (p : Part n) (hp : p ∈ ps) : (keys p).Perm p.keys := by
    obtain ⟨_,_,rd⟩ := layout.lay.ready p hp
    exact rd.keys
  let all := fun P => price P + 23*(jobs P).length+1
  have run : SweepK.Schedule Z.body H W x (x-9) V d (SweepK.Avoid U (SweepK.slots ps pt keys))
      st tasks jobs all := by
    intro P rest mem
    obtain ⟨M,e,rd⟩ := valid P rest mem
    exact rd.run P Z hn level bits axes keep pos (PayK.trial_fits (uniform.capacity_le ne) size) size d
  obtain ⟨t,l,time,ev,z',o',mod',cap',acc,fr,table,seeds⟩ :=
    program_eval ps (by omega) pos quiet (fun p hp => (uniform p hp).2.1)
      (fun p hp => width p hp i hi) layout perm run anc z o mod
  refine ⟨t,l,d,root,S,?_,ev,z',o',mod',cap'.trans capM,acc,fr,layout.lay.sub,table,seeds⟩
  refine Nat.le_trans (Nat.add_le_add_right time _) ?_
  rw [show all = (fun P => price P+23*(jobs P).length+1) from rfl,
    SweepK.time_eq ps ws price perm correct]
  exact cost

end MSSC.RAM.Flow.ChunkK
