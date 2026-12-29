import ClockSpectra.Cap3CoverBase

namespace ClockSpectra.Decision.Cap3
open Profile Pump
variable {P : Rules}

theorem mem_blocks (w : W) : w ∈ blocks w.length := by
  induction w with
  | nil => exact List.mem_singleton_self _
  | cons i w ih =>
    rw [List.length_cons,blocks]
    exact List.mem_flatMap.mpr ⟨i,Prune.mem_letters _,List.mem_map.mpr ⟨w,ih,rfl⟩⟩

theorem mem_words {w : W} (hne : w ≠ []) (hl : w.length ≤ 3) : w ∈ words := by
  have hp := List.length_pos_iff.mpr hne
  have hm := mem_blocks w
  simp only [words,List.mem_append]
  rcases (show w.length = 1 ∨ w.length = 2 ∨ w.length = 3 by omega) with he|he|he <;>
    rw [he] at hm <;> simp [hm]

theorem length_two (hr : Residual P) (hc : ∀ i, (P i).length ≤ 3) :
    ∃ i, (P i).length = 2 := by
  apply Classical.byContradiction
  intro he
  have hp : Prune.parityTest P = true := by
    apply List.any_eq_true.mpr
    refine ⟨[0],by decide,List.all_eq_true.mpr ?_⟩
    intro i _
    have hn := List.length_pos_iff.mpr (hr.nonempty i)
    have hl := hc i
    have ht : (P i).length ≠ 2 := fun hh => he ⟨i,hh⟩
    change (Prune.bitSum (Prune.column P 0) (P i) ^^ false) = true
    rw [Bool.xor_false,Prune.column_zero]
    simp [parity]
    omega
  rw [hr.parity] at hp
  contradiction

theorem prune_none (hp : prune.run P = none) : Prune.removeOne P = none := by
  change Prune.recognize P = none at hp
  unfold Prune.recognize at hp
  split at hp
  · contradiction
  split at hp
  · contradiction
  cases he : Prune.removeOne P with
  | none => rfl
  | some i => simp [he] at hp

theorem listed_of_check (h : solve P = none) (hc : ∀ i, (P i).length ≤ 3)
    (ht : check P = true) : listed P = true := by
  have hr := unresolved h
  have hs : shortlist P = true := by
    obtain ⟨i,hi⟩ := hr.long
    obtain ⟨j,hj⟩ := length_two hr.toResidual hc
    simp only [shortlist,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.all_eq_true,
      Prune.mem_letters,forall_const,true_and,decide_eq_true_eq,bne_iff_ne,
      Bool.not_eq_true',hr.reducible,hr.parity]
    exact ⟨⟨⟨⟨⟨⟨hr.critical,⟨i,hi⟩⟩,⟨j,hj⟩⟩,hr.noDoubling⟩,trivial⟩,hr.proper.1⟩,trivial⟩
  simp only [solve,main,basic,tailStage,thenTry_none] at h
  obtain ⟨⟨_,hp,hc',_,hs',ht'⟩,hm,he,_⟩ := h
  simpa [check,hs,prune_none hp,earlier,hc',hs',ht',hm,he] using ht

end ClockSpectra.Decision.Cap3
