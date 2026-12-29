import ClockSpectra.NoneraseMiddle
import ClockSpectra.PruneParity

/-! The three odd closed pairs with an unrestricted third production. -/
namespace ClockSpectra.OddPair
open Profile Prune

def triple (s : W) (i j : Letter) : Prop :=
  s = [i,j,j] ∨ s = [j,i,j] ∨ s = [j,j,i]

instance (s : W) (i j : Letter) : Decidable (triple s i j) := by
  unfold triple
  infer_instance

structure Shape (P : Profile.Rules) : Prop where
  one : triple (P 1) 1 2
  two : P 2 = [1]

variable {P : Profile.Rules}

theorem Shape.odd (h : Shape P) (i : Letter) (hi : 0 ≠ i) : parity (P i) = true := by
  rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hi with rfl|rfl
  · rcases h.one with e|e|e <;> simp [e]
  · simp [h.two]

theorem Shape.column1 (h : Shape P) (he : parity (P 0) = false) (w : W) :
    bitSum (column P 1) w = (parity w ^^ decide (w.count 0 % 2 = 1)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [bitSum,parity_cons,ih,show column P 1 i = parity (P i) from column_zero P _]
    by_cases e : i = 0
    · rw [e,he,List.count_cons_self]
      rw [show decide ((w.count 0 + 1)%2=1) = !decide (w.count 0 % 2 = 1) by
        apply Bool.eq_iff_iff.mpr; simp; omega]
      simp
    · simp [List.count_cons_of_ne e,h.odd _ (Ne.symm e)]

theorem Shape.blocked (h : Shape P) (he : parity (P 0) = false)
    (hc : (P 0).count 0 % 2 = 1) : HasClass P .I := by
  apply parity_blocked (ks := [1])
  intro i _
  change (bitSum (column P 1) (P i) ^^ false) = true
  rw [h.column1 he,Bool.xor_false]
  rcases (by decide : ∀ j : Letter, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · simp [he,hc]
  · rcases h.one with e|e|e <;> rw [e] <;> decide
  · rw [h.two]; decide

theorem Shape.fixed (h : Shape P) (hp : P 0 = [0,0]) : HasClass P .II := by
  apply Binary.classII (Binary.pulse_of_zero (Binary.fixed_pair hp))
  rintro m ⟨w,hw⟩
  have he : parity (P 0) = false := by simp [hp]
  have hh (u : W) : bitSum (column P 1) (u.flatMap P) = parity (u.flatMap P) := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      rw [List.flatMap_cons,parity_append,bitSum_append,ih,h.column1 he]
      have hc : (P i).count 0 % 2 = 0 := by
        rcases (by decide : ∀ j : Letter, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
        · rw [hp]; decide
        · rcases h.one with e|e|e <;> rw [e] <;> decide
        · rw [h.two]; decide
      simp [hc]
  have hx : parity (sweep P false w) = m 1 := hw.2 [false]
  have hz := column_vanish (realizes_step hw false) 0
  rw [← hx,sweep_stripe,← hh]
  rw [sweep_stripe] at hz
  exact hz

theorem Shape.unavailable (h : Shape P) (h2 : 2 ≤ (P 0).count 0)
    (hm : P 0 ≠ [0,0]) : ¬Bounded P [0] := by
  by_cases hg : 2 < (P 0).count 0
  · exact fun hb => Nat.not_lt_of_le (diagonal_le hb) hg
  let q := fun i : Letter => if i = 0 then 0 else if i = 1 then 2 else 1
  have hz : 0 < Prune.mass q (P 0) := by
    by_cases he : ∀ i ∈ P 0, i = 0
    · have hlen := List.count_eq_length.mpr (show ∀ i ∈ P 0, (0 : Letter) = i from
        fun i hi => (he i hi).symm)
      exact (hm (Binary.pair_of_sole _ (by omega) he)).elim
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp he
      obtain ⟨hi,hn⟩ := Classical.not_imp.mp hi
      have hl := mass_member hi q
      exact Nat.lt_of_lt_of_le (show 0 < q i by unfold q; rw [ite_eq_right hn]; split <;> decide) hl
  have hd : Drift P q (Prune.mark 0) := by
    intro i
    rcases (by decide : ∀ j : Letter, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
    · change 2*0+1 ≤ Prune.mass q (P 0) ∧ 2*1 ≤ Prune.applyM P (Prune.mark 0) 0
      rw [Prune.applyM,mark_mass]; exact ⟨hz,h2⟩
    · rcases h.one with e|e|e <;> simp [Prune.applyM,e,Prune.mass,q,Prune.mark]
    · simp [Prune.applyM,h.two,Prune.mass,q,Prune.mark]
  exact drift_unbounded hd (C := 2) (fun i => by unfold q; split; decide; split <;> decide)
    (i := 0) (by simp [Prune.mark])

def classify (P : Profile.Rules) : Label :=
  if parity (P 0) then .I
  else if (P 0).count 0 % 2 = 1 then .I
  else if P 0 = [0,0] then .II
  else if 0 ∈ P 0 then Binary.binary (Prune.delete P 0)
  else if P 1 = [2,1,2] then Middle.classify P
  else Outside.classify P

theorem classify_correct (h : Shape P) : HasClass P (classify P) := by
  unfold classify
  split
  next ho =>
    apply Binary.odd_only
    intro i
    by_cases h' : 0 = i
    · exact h' ▸ ho
    · exact h.odd _ h'
  next ho =>
    have he : parity (P 0) = false := Bool.eq_false_iff.mpr ho
    split
    next hc => exact h.blocked he hc
    next hc =>
      split
      next hp => exact h.fixed hp
      next hp =>
        split
        next hm =>
          have := List.count_pos_iff.mpr hm
          exact binary_reduction (h.unavailable (by omega) hp)
        next hm =>
          split
          next hd => exact Middle.classify_correct ⟨hd,h.two,hm,he⟩
          next hd =>
            have hs : P 1 = [1,2,2] ∨ P 1 = [2,2,1] := by
              rcases h.one with e|e|e
              · exact .inl e
              · contradiction
              · exact .inr e
            exact Outside.classify_correct ⟨hs,h.two,hm,he⟩

end ClockSpectra.OddPair

