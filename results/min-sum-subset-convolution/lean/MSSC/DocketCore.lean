import MSSC.DocketReady
import MSSC.DocketBounds
import MSSC.DocketSpace
import MSSC.DocketWords

/-! One prepared directory per stage suffices for the joint trial
program. The cost is measured on the unrelocated panel calls. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK
open CollectK PanelK.Design

variable {n s r w K J digit β k cap rounds H W T t₀ : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles}
    {f g h : Table n} {R : Nat → Prop} {view : Mem}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)

def prepared (ps : List (Part n)) (β k : Nat) (f g h : Table n) (ρ : Roles)
    (cap rounds H W T t₀ : Nat) (R : Nat → Prop) (view : Mem) :=
  let q := ScoreK.trialBits n β rounds
  let j := 24*rounds+1
  ∀ i, i < rounds →
    let E := min cap.log2 (bitWidth rounds cap*(i+1))
    let B := PayK.reportReserve rounds cap i (pool β k f g h ps i).cap
    ∃ (m quota : Nat) (Y : Design n m (m/K+1) w L) (p : Part n) (S : Y.Split p i) (F : Series S quota),
    ∃ d x a b ws U V st root pt work keys z base e,
      let region := SweepK.Avoid U (SweepK.slots ps pt keys)
      let jobs := F.allTasks Series.emptyPorts
      F.parts = ps ∧
      SweepK.Layout ps β k f g h q i B (rounds-1-i) rounds H W d x (x-9) a b
        R view ws U V st root pt work keys jobs.length ∧
      AxisK.Prepared β k q f g h ρ st ∧
      (∀ l, BundleK.axisKept n l → BundleK.fixed region l) ∧
      F.Ready Z (slotOf pt keys) z base β q H W x j E e ρ region st ∧
      (jobs.map fun P => P.charge Z j n β E).sum + 23*(active ps).length +
        8*jobs.length + 8*ws.length + 26 + StageK.budget ps i (AxisK.digits n β q) t₀ B ≤ T

private theorem key_perm (ps : List (Part n)) (keys : Part n → List (Join.Label n))
    (eq : ∀ p ∈ ps, (keys p).Perm p.keys) :
    (ps.flatMap fun p => p.keys.map (Prod.mk p)).Perm
      (ps.flatMap fun p => (keys p).map (Prod.mk p)) := by
  induction ps with
  | nil => exact .refl _
  | cons a ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact ((eq a List.mem_cons_self).symm.map _).append
      (ih fun p hp => eq p (List.mem_cons_of_mem _ hp))

theorem stages_of_prepared
    (data : prepared Z ps β k f g h ρ cap rounds H W T t₀ R view) :
    MosaicK.stages Z ps β k f g h ρ cap rounds H W T t₀ R view := by
  intro i hi
  obtain ⟨m,quota,Y,p,S,F,d,x,a,b,ws,U,V,st,root,pt,work,keys,z,base,e,eq,
    layout,axes,keep,ready,cost⟩ := data i hi
  let dst := slotOf pt keys
  refine ⟨F.plan Z dst z base,d,x,a,b,ws,U,V,st,root,pt,work,keys,F.location Z dst base,
    ?_,axes,keep,?_,?_,?_⟩
  · rw [F.plan_length]
    exact layout
  · have perm := F.plan_perm Z dst z base
    rw [eq] at perm
    apply perm.trans
    apply key_perm
    intro q hq
    obtain ⟨_,_,rd⟩ := layout.ready q hq
    exact rd.keys
  · intro A rest suf
    exact ⟨_,_,ready.batch f g h k A rest suf⟩
  · rw [F.plan_charge,F.plan_length]
    exact cost

end MSSC.RAM.Flow.DocketK
