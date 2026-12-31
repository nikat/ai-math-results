import MSSC.CutCover

/-! A single placement has no repeated cuts. Repetition across
different orders remains possible in the covering family. -/
namespace MSSC.Covering
open Mixed

variable {n : Nat} {p : List Nat} {B : Shape} {y : List Tint} {c : Cut n}

theorem placementWords_nodup (B : Shape) : (placementWords B).Nodup := by
  induction B with
  | nil => simp [placementWords]
  | cons q qs ih =>
    rw [placementWords,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro u _
      exact List.Pairwise.map _ (fun _ _ ne e => ne ((List.append_right_inj _).mp e)) ih
    · apply (nodup_typeWords q).imp_of_mem
      intro u v hu hv ne a ha b hb eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ne (List.append_inj_left eq
        ((mem_typeWords.mp hu).length_eq.trans (mem_typeWords.mp hv).length_eq.symm))

theorem readOrder_unorder (hp : (List.range n).Perm p) (len : y.length = n) :
    readOrder p (List.ofFn (unorder n p y)) = y := by
  have nd := hp.nodup List.nodup_range
  unfold readOrder
  apply List.ext_getElem (by rw [List.length_map,←hp.length_eq,List.length_range,len])
  intro i hi h
  rw [List.length_map] at hi
  have inside := List.mem_range.mp (hp.mem_iff.mpr (List.getElem_mem hi))
  rw [List.getElem_map,List.getElem?_ofFn,dite_eq_left inside,Option.getD_some]
  change y[p.idxOf p[i]]?.getD default = y[i]
  rw [nd.idxOf_getElem i hi,List.getElem?_eq_getElem h,Option.getD_some]

def splitCuts (n : Nat) (B : Shape) (p : List Nat) : List (Cut n) :=
  (placementWords B).map fun y => decode (unorder n p y)

theorem splitCuts_length (n : Nat) (B : Shape) (p : List Nat) :
    (splitCuts n B p).length = partCount B := by
  rw [splitCuts,List.length_map,placementWords_length]

theorem splitCuts_words (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (splitCuts n B p).map (fun c => readOrder p (List.ofFn (encode c))) =
      placementWords B := by
  rw [splitCuts,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro y hy
  simp only [Function.comp_apply,encode_decode,id_eq]
  exact readOrder_unorder hp ((mem_placementWords.mp hy).flatten_perm.length_eq.trans len)

theorem splitCuts_nodup (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (splitCuts n B p).Nodup := by
  refine List.Pairwise.of_map (S := Ne) (fun c => readOrder p (List.ofFn (encode c)))
    (fun _ _ ne eq => ne (congrArg (fun c => readOrder p (List.ofFn (encode c))) eq)) ?_
  rw [splitCuts_words hp len]
  exact placementWords_nodup B

theorem splitCuts_legal (hc : c ∈ splitCuts n B p) : Legal c := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  exact legal_decode _

theorem mem_splitCuts (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    c ∈ splitCuts n B p ↔ Legal c ∧ Arranged B (readOrder p (List.ofFn (encode c))) := by
  rw [←mem_placementWords]
  constructor
  · intro hc
    refine ⟨splitCuts_legal hc,?_⟩
    rw [←splitCuts_words hp len]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · rintro ⟨legal,h⟩
    refine List.mem_map.mpr ⟨_,h,?_⟩
    rw [unorder_readOrder hp,decode_encode legal]

end MSSC.Covering
