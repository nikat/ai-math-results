import MSSC.CellSumTags
import MSSC.CellSumRows

/-! Each emitted report is charged only at its open cell. The accounting
uses the original multiplicity of the tags and the unique list of keys. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join Covering.Tier

variable {n V : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)
  (i : Nat) (pos : 0 < V) (d β k : Nat) (f g h : Table n) (pay : Label n → Nat)

def tagLabel (F : Fin n → Bool) (z : OrderK.Report) : Label n :=
  let x := tagKey F z
  (Plan.keyIndex n x.1,Plan.keyIndex n x.2)

def costTag (z : OrderK.Report) : Nat :=
  let l := tagLabel F z
  if opened l then pay l else 0

theorem tagLabel_eq {z : OrderK.Report} {l : Label n} (eq : tagKey F z = keyVal l) :
    tagLabel F z = l := by
  simp only [tagLabel,eq,keyVal,Plan.keyIndex_val]

theorem costTag_eq {z : OrderK.Report} {l : Label n} (eq : tagKey F z = keyVal l) :
    costTag F opened pay z = if opened l then pay l else 0 := by
  simp only [costTag,tagLabel_eq F eq]

private theorem sum_add {α : Type} (xs : List α) (u v : α → Nat) :
    (xs.map (fun l => u l + v l)).sum = (xs.map u).sum + (xs.map v).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
    omega

private theorem delta (l : Label n) {ls : List (Label n)} (nd : ls.Nodup) :
    (ls.map (fun a => pay a * (if l = a then 1 else 0))).sum =
      if l ∈ ls then pay l else 0 := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.sum_cons,ih nd.2]
    by_cases e : l = x
    · subst x
      simp [nd.1]
    · simp [e]

theorem tags_pay (zs : List OrderK.Report)
    (good : ∀ z ∈ zs, ∃ l ∈ s.cellKeys F, tagKey F z = keyVal l) :
    (zs.map (costTag F opened pay)).sum =
      (((s.cellKeys F).filter opened).map fun l =>
        pay l * zs.countP (fun z => decide (tagKey F z = keyVal l))).sum := by
  induction zs with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons z zs ih =>
    obtain ⟨l,mem,eq⟩ := good z List.mem_cons_self
    rw [List.map_cons,List.sum_cons,ih (fun y hy => good y (List.mem_cons_of_mem _ hy))]
    simp only [List.countP_cons,decide_eq_true_eq,eq,keyVal_inj,Nat.mul_add]
    rw [sum_add,delta pay l (List.filter_sublist.nodup (s.cellKeys_nodup F)),costTag_eq F opened pay eq]
    simp only [List.mem_filter,mem,true_and]
    omega

theorem stageTags_pay :
    ((stageTags s F maps i pos d β k f g h).map (costTag F opened pay)).sum =
      (((s.cellKeys F).filter opened).map fun l =>
        let c := s.cell F opened (s.stageMap F maps) l
        pay l * (c.masks i).reports s.r c.cuts (ExactFilter.Readout.query (s.encoder β k f g h) V)).sum := by
  rw [tags_pay s F opened pay _ (fun _ hz => stageTags_mem s F maps i pos d β k f g h hz)]
  exact congrArg List.sum (List.map_congr_left fun l _ =>
    congrArg (pay l * ·) (stageTags_count s F opened maps i pos d β k f g h l))

end MSSC.RAM.Flow.CellSumK
