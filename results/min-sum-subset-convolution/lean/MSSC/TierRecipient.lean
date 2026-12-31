import MSSC.ChooseDescriptions
import MSSC.JoinPrepared

/-! Reordering the three classes of a legal cut and exchanging its
two input labels is a bijection onto valid recipient pairs. -/
namespace MSSC.Covering.Join
open Mixed

variable {n : Nat} (r : Roles) {c d : Cut n} {T J : Index n}
  {xs : List (Cut n)} {ts js : List (Index n)}

private theorem valid_other (h : Valid T J) : Valid T (other T J) := by
  apply (valid_bits _ _).mpr
  intro i hi
  rw [other_bit h,Bool.and_eq_true] at hi
  exact hi.1

private theorem other_involutive (h : Valid T J) : other T (other T J) = J := by
  apply index_ext
  intro i
  change bitsOf (other T (other T J)) i = bitsOf J i
  rw [other_bit (valid_other h),other_bit h]
  cases e : bitsOf J i with
  | false => simp
  | true => simp [(valid_bits T J).mp h i e]

theorem recipient_valid (c : Cut n) : Valid (recipient r c).1 (recipient r c).2 :=
  valid_other (roleCut_legal r c)

/-- Undo the exchange of input labels and then undo the role permutation. -/
def unrecipient (z : Label n) : Cut n := roleCut r.reverse (z.1,other z.1 z.2)

theorem unrecipient_legal (z : Label n) : Legal (unrecipient r z) := roleCut_legal _ _

theorem unrecipient_recipient (h : Legal c) : unrecipient r (recipient r c) = c := by
  rw [unrecipient,recipient_left]
  exact roleCut_reverse r h

theorem recipient_unrecipient (h : Valid T J) : recipient r (unrecipient r (T,J)) = (T,J) := by
  have legal : Legal (T,other T J) := valid_other h
  have undo : roleCut r (unrecipient r (T,J)) = (T,other T J) := roleCut_reverse r.reverse legal
  simp only [recipient,undo,other_involutive h]

theorem recipient_inj (hc : Legal c) (hd : Legal d) (eq : recipient r c = recipient r d) :
    c = d := by
  rw [← unrecipient_recipient r hc,eq,unrecipient_recipient r hd]

theorem recipient_exists (h : Valid T J) : ∃ c, Legal c ∧ recipient r c = (T,J) :=
  ⟨unrecipient r (T,J),unrecipient_legal r _,recipient_unrecipient r h⟩

theorem recipients_nodup (hc : xs.Nodup) (legal : ∀ c ∈ xs, Legal c) :
    (recipients r xs).Nodup := by
  rw [recipients,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply hc.imp_of_mem
  intro c d h k ne eq
  exact ne (recipient_inj r (legal c h) (legal d k) eq)

theorem recipients_perm (hc : xs.Nodup) (legal : ∀ c ∈ xs, Legal c)
    (ht : ts.Nodup) (hj : js.Nodup)
    (mem : ∀ c, Legal c → (c ∈ xs ↔ (recipient r c).1 ∈ ts ∧ (recipient r c).2 ∈ js)) :
    (recipients r xs).Perm (validLabels ts js) := by
  apply perm_of_nodup (recipients_nodup r hc legal)
    (show (validLabels ts js).Nodup from pairs_nodup ht hj)
  rintro ⟨T,J⟩
  rw [recipients,List.mem_map,validLabels,mem_pairs,decide_eq_true_eq]
  constructor
  · rintro ⟨c,hc,eq⟩
    have h := (mem c (legal c hc)).mp hc
    have v := recipient_valid r c
    rw [eq] at h v
    exact ⟨h.1,h.2,v⟩
  · rintro ⟨ht,hj,h⟩
    obtain ⟨c,hc,eq⟩ := recipient_exists r h
    refine ⟨c,(mem c hc).mpr ?_,eq⟩
    rw [eq]
    exact ⟨ht,hj⟩

end MSSC.Covering.Join
