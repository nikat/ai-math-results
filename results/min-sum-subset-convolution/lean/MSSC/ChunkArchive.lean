import MSSC.ChunkArchiveCore
import MSSC.ChunkStages

/-! One fixed archive drives every stage. The label permutation in
each local packet transfers the prepared panel schedule to the
buffered reader without changing the schedule's charge. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK ArchiveK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}
    {Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit}
    {sheets : (i : Nat) → i < J → Sheet n i K w L}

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

theorem Ready.stages (ready : Ready Z sheets A ps β cap d floor dir b x e H W t₀ T)
    (geo : Place A ps J d cut floor b x)
    (loaded : Loaded A ps G J d b (denominator ps J cap) (J+1) (cap*(active ps).length)
      x dir β k cap (trialBits n β J) (patches Z sheets A ps cap d x dir) f g h ρ v)
    (tables : BundleK.Tables ps β k f g h (trialBits n β J) J H W (region A ps J d cut b x) v A.root)
    (ok : Uniform ps ρ cap)
    (sites : ∀ y, floor ≤ y → ∀ i < J, ∀ p ∈ ps,
      A.Site p i J (storage n (A.keys p).length) y) :
    ChunkK.stages Z ps β k f g h ρ cap J H W T t₀ (region A ps J d cut b x) v := by
  intro i hi
  let U := sheets i hi
  have fit := ready.fits i hi
  let base := U.family.imageBase Z dir
  have bot := (U.family.image_fit Z A.target U.z fit.left fit.right).1
  have localSites := sites _ bot i hi
  obtain ⟨a,stage⟩ := call geo loaded tables fit localSites hi ready.same ready.hs
    (by rw [patches,dite_eq_left hi]) ready.endAt (fun p hp => ready.width p hp i hi) ready.bits ok
  have quota : quotaFor ps J cap i = PayK.reportReserve J cap i (pool β k f g h ps i).cap := by
    rw [quotaFor,volume_eq β k f g h]
  rw [← quota]
  let jobs := (U.family.allTasks Series.emptyPorts).length
  let xs := U.family.cells Z A.target U.z base
  let R := region A ps J d cut b x
  refine ⟨U.family.plan Z A.target U.z base,d,x,a,b,
    A.state ps i J 0 d x jobs base xs,A.live ps i J 0 d x jobs base xs R,
    A.stable ps i J 0 R,A.updated ps i J 0 d x jobs base xs v,A.root,A.pt,A.work,A.keys,
    U.family.location Z A.target base,?_,
    stage.sources.prepared stage.stored stage.inputs stage.axes,
    fun l hl => stage.sources.preserve stage.stored l (stage.axes l hl),?_,?_,?_⟩
  · rw [U.family.plan_length]
    exact stage.template localSites
  · have perm := U.family.plan_perm Z A.target U.z base
    rw [show U.family.parts = ps from fit.parts] at perm
    exact perm.trans (key_perm ps A.keys (fun p hp => (localSites p hp).keys))
  · intro P rest suf
    exact ⟨_,_,stage.ready.batch f g h k P rest suf⟩
  · rw [U.family.plan_charge,U.family.plan_length,stage.sources.state_length]
    unfold xs
    rw [U.family.cells_size]
    exact ready.charge i hi

end MSSC.RAM.Flow.ChunkK
