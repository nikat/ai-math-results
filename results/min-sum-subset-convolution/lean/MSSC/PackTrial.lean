import MSSC.PackReady

/-! A purely data-level interface to a whole joint filter round.
The fixed code, batch indices and tape layout precede the candidate
modulus. Stage-dependent write lists permit reuse between trials. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

open ExactFilter Mixed
variable {cap rounds T t₀ : Nat} {view : Mem} {ps : List (Part n)}
  (Z : ScaledEngine u v b c s r K J w digit)

def scaledStages (ps : List (Part n)) (β k : Nat) (f g h : Table n) (ρ : Roles)
    (cap rounds H W T t₀ : Nat) (R : Nat → Prop) (view : Mem) :=
  let q := ScoreK.trialBits n β rounds
  let j := 24*rounds+1
  ∀ i, i < rounds →
    let E := min cap.log2 (bitWidth rounds cap*(i+1))
    let B := PayK.reportReserve rounds cap i (pool β k f g h ps i).cap
    ∃ (tasks : List (Batch n u v b c s w K)), ∃ d x a b ws U S st root pt work keys dir,
      let region := SweepK.Avoid U (SweepK.slots ps pt keys)
      SweepK.Layout ps β k f g h q i B (rounds-1-i) rounds H W d x (x-9) a b
        R view ws U S st root pt work keys tasks.length ∧
      AxisK.Prepared β k q f g h ρ st ∧
      (∀ l, BundleK.axisKept n l → BundleK.fixed region l) ∧
      (tasks.flatMap fun P => P.parts.flatMap fun t =>
        (P.labels t).map fun l => (t,l)).Perm (ps.flatMap fun t => (keys t).map fun l => (t,l)) ∧
      (∀ P rest, (P::rest) <:+ tasks → ∃ M e,
        P.Normalized Z β k f g h ρ q i H W x dir (rest.length+1) j n E M e region st (slotOf pt keys)) ∧
      (tasks.map fun P => P.normCharge Z j n β E).sum + 23*(active ps).length +
        8*tasks.length + 8*ws.length + 26 + StageK.budget ps i (AxisK.digits n β q) t₀ B ≤ T

theorem scaled_pipeline (hn : 3 ≤ n) (level : k ≤ β) (le : cap ≤ 2^n)
    (width : AxisK.digits n β (ScoreK.trialBits n β rounds)+4 ≤ W)
    (ready : scaledStages Z ps β k f g h ρ cap rounds H W T t₀ R view) :
    SweepK.Pipeline ps β k f g h cap rounds H W T t₀ R view (fun _ => Z.body) := by
  intro i hi
  obtain ⟨tasks,d,x,a,b,ws,U,S,st,root,pt,work,keys,dir,
    layout,axes,keep,part,valid,cost⟩ := ready i hi
  refine ⟨_,tasks,d,x,x-9,a,b,ws,U,S,st,root,pt,work,keys,layout,?_⟩
  intro V pos size _
  let jobs := fun P : Batch n u v _ c s w K => P.normJobs Z (slotOf pt keys) β k f g h i V
  let price := fun P : Batch n u v _ c s w K =>
    P.normCharge Z (24*rounds+1) n β (min cap.log2 (bitWidth rounds cap*(i+1)))
  have perm := SweepK.cover_perm tasks jobs Batch.parts (fun P => P.normRows Z)
    Batch.labels ps keys id (slotOf pt keys) β k f g h i V part (fun _ _ => .refl _)
  have correct (p : Part n) (hp : p ∈ ps) : (keys p).Perm p.keys := by
    obtain ⟨_,_,rd⟩ := layout.ready p hp
    exact rd.keys
  refine ⟨jobs,fun P => price P + 23*(jobs P).length+1,?_,perm,?_⟩
  · rw [SweepK.time_eq ps ws price perm correct]
    exact cost
  · intro P rest mem
    obtain ⟨M,e,rd⟩ := valid P rest mem
    exact rd.run P Z hn level width axes keep pos (PayK.trial_fits le size) size d

end MSSC.RAM.Flow.MosaicK
