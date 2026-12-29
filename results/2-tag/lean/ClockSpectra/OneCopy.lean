import ClockSpectra.OneCopyCharacter
import ClockSpectra.PruneCost
import ClockSpectra.ProfileProof

/-!
# Recognition and costs with a single upper self-copy

The upper letter can be discarded for the spectrum, even when it is
bounded. All masks have representatives of length at most three in
the lower subsystem. No incidence bound is needed on the lower rule.
-/
namespace ClockSpectra.OneCopy
variable {P : Rules} {m : Mask}

abbrev lowerTable (P : Rules) := Prune.delete P 0
def classify (P : Rules) := Binary.erasing (lowerTable P) 0

theorem erase_lower (h : Shape P) : lowerTable P 1 = [] := by
  change (if (0 : Fin 3) ∈ P 2 then _ else (P 2).map _) = []
  simp [h.erase]

theorem rule_lower (h : Shape P) : lowerTable P 0 = (P 1).map (Prune.rename 0) := by
  exact ite_eq_right h.lower

private theorem count_rename (e : Fin 3) (w : List (Fin 3)) :
    (w.map (Prune.rename e)).count 0 = w.count (Prune.keep e 0) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.count_cons,ih,List.count_cons]
    by_cases hj : i = Prune.keep e 0 <;> simp [Prune.rename,hj]

theorem lift_lower (h : Shape P) (hu : Realizes (lowerTable P) (lowerTable P 0) m) :
    Realizes P (P 1) m := by
  have hl (w : List (Fin 3)) (hn : 0 ∉ w) :
      (w.map (Prune.rename 0)).map (Prune.keep 0) = w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [List.mem_cons,not_or] at hn
      simp [Prune.keep_rename _ _ (Ne.symm hn.1),ih hn.2]
  have eq := Prune.map_clock (Prune.of_delete P 0) hu
  change Realizes P ((lowerTable P 0).map (Prune.keep 0)) m at eq
  rw [rule_lower h,hl _ h.lower] at eq
  exact eq

private theorem unavailable_lower (h : Shape P) (hu : ¬ Bounded P [1]) :
    HasClass P .II := by
  let Q := Prune.delete P 1
  have he : Q 1 = [] := by
    change (if (1 : Fin 3) ∈ P 2 then _ else (P 2).map _) = []
    simp [h.erase]
  have cnt : (Q 0).count 0 = 1 ∨ (Q 0).count 0 = 3 := by
    change (if (1 : Fin 3) ∈ P 0 then [0,0,0] else (P 0).map (Prune.rename 1)).count 0 = _ ∨ _
    by_cases hx : (1 : Fin 3) ∈ P 0
    · right; simp [Q,Prune.delete,show Prune.keep 1 0 = 0 from rfl,hx]
    · left; rw [ite_eq_right hx,count_rename]; exact h.upper
  have hc := Binary.erasing_correct (by decide : (0 : Fin 2) ≠ 1) (by decide) he
  have hr : Binary.erasing Q 0 = .II := by
    unfold Binary.erasing
    rw [ite_eq_right (show (Q 0).count 0 ≠ 0 by omega),
      ite_eq_right (show (Q 0).count 0 ≠ 2 by omega)]
    simp
  rw [hr] at hc
  exact Prune.lift_class hu hc

private theorem only_eraser (h : Shape P) (hc : classify P = .II) (hm : spectrum P m) :
    m 1 = false := by
  cases hp : parity (P 1)
  · exact even_lower h hp hm
  by_cases hb : Bounded P [1]
  · have hcl := Prune.diagonal_le hb
    have hodd : (P 1).count 1 % 2 = 1 := by
      have hr : parity (lowerTable P 0) = true := by
        rw [rule_lower h]
        simpa [parity] using hp
      have cn : (lowerTable P 0).count 0 = (P 1).count 1 := by
        rw [rule_lower h,count_rename]; rfl
      unfold classify Binary.erasing at hc
      rw [ite_eq_left hr,cn] at hc
      split at hc
      · contradiction
      next =>
        split at hc
        · split at hc <;> contradiction
        · omega
    have ho := Prune.odd_obstructed P h.erase (by
      rw [h.upper,List.count_eq_zero.mpr h.lower]
      simpa using hodd)
    obtain ⟨j,hj⟩ := (suffix_member_iff ..).mp ⟨_,hm,rfl⟩
    exact congrFun (Cost.parity_case P ho hj) 0
  · exact ((unavailable_lower h hb m).mp hm) 0


theorem upper (h : Shape P) (hm : spectrum P m) : space (classify P) m := by
  have hc : classify P = .II ∨ classify P = .III ∨ classify P = .IV := by
    unfold classify Binary.erasing
    split
    · split
      · exact .inr (.inl rfl)
      · split
        · split <;> decide
        · exact .inl rfl
    · exact .inl rfl
  obtain ⟨hd,hw⟩ := Binary.erasing_witness (by decide : (0 : Fin 2) ≠ 1)
    (by decide) (erase_lower h)
  rcases hc with hc|hc|hc
  · rw [hc]
    exact fun i => only_eraser h hc (spectrum_drop hm i)
  · rw [hc]
    intro i
    exact recurrence h (lift_lower h (hd hc)) rfl rfl hm i
  · rw [hc]
    intro i
    exact recurrence h (lift_lower h (hw hc)) rfl rfl hm i

theorem short (h : Shape P) (hm : space (classify P) m) :
    ∃ k, k ≤ 3 ∧ ProgramLength P m k := by
  have hc := Binary.erasing_correct (by decide : (0 : Fin 2) ≠ 1) (by decide) (erase_lower h)
  obtain ⟨k,hk,ha⟩ := Prune.erase_binary_cost (erase_lower h) ((hc m).mpr hm)
  exact ⟨k,hk,Prune.map_length (Prune.of_delete P 0) ha⟩

theorem classify_correct (h : Shape P) : HasClass P (classify P) := by
  intro m
  refine ⟨upper h,fun hm => ?_⟩
  obtain ⟨k,_,hk⟩ := short h hm
  exact (spectrum_iff_length ..).mpr ⟨_,hk⟩

theorem settled (P : Rules) (he : P 2 = []) (hl : 0 ∉ P 1) (hu : (P 0).count 0 = 1) :
    Profile.Settled P (classify P) 9 := by
  have h : Shape P := ⟨he,hl,hu⟩
  refine ⟨classify_correct h,fun m hm => ?_⟩
  obtain ⟨k,hk,ha⟩ := short h hm
  exact ⟨k,by omega,ha⟩

end ClockSpectra.OneCopy
