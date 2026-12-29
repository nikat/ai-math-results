import ClockSpectra.NoneraseEarly
import ClockSpectra.NoneraseRadix

/-! Effective tests for cap two and the even closed-pair branches. -/
namespace ClockSpectra.NonErase
open Profile
variable {P : Rules}

def axes : List (Letter × Letter) :=
  (Prune.letters 3).flatMap fun i => (Prune.letters 3).map fun j => (i,j)

theorem axes_mem (i j : Letter) : (i,j) ∈ axes :=
  List.mem_flatMap.mpr ⟨i,Prune.mem_letters _,List.mem_map.mpr ⟨j,Prune.mem_letters _,rfl⟩⟩

def normalize (P : Rules) (t : Letter × Letter) :=
  exchange (exchange P t.1 2) t.2 1

theorem normalize_back {c : Label} {t : Letter × Letter}
    (hc : HasClass (normalize P t) c) : HasClass P c := by
  intro m
  rw [← hc m,spectrum_iff_length,spectrum_iff_length]
  simp only [normalize,exchange_length]

def radixTest (P : Rules) (t : Letter × Letter) : Bool :=
  decide (normalize P t 1 = [2] ∧ normalize P t 2 = [1,1,1,1])

theorem radixTest_sound {t : Letter × Letter} (h : radixTest P t = true) :
    HasClass P (radixClass (normalize P t)) := by
  apply normalize_back (t := t)
  have hs := of_decide_eq_true h
  exact radix_correct ⟨hs.1,hs.2⟩

theorem radixTest_complete {i j : Letter} (hne : i ≠ j)
    (hi : P i = [j]) (hj : P j = [i,i,i,i]) :
    ∃ t ∈ axes, radixTest P t = true := by
  let k := transpose j 2 i
  have hk : k ≠ 2 := by
    exact (by decide : ∀ i j : Letter, i ≠ j → transpose j 2 i ≠ 2) i j hne
  have hk' : transpose k 1 2 = 2 := by simp [transpose,Ne.symm hk]
  have hh : transpose k 1 1 = k := (by decide : ∀ l : Letter, transpose l 1 1 = l) k
  have hg : transpose j 2 2 = j := (by decide : ∀ l : Letter, transpose l 2 2 = l) j
  have hm : transpose j 2 j = 2 := by simp [transpose]
  have hr : transpose k 1 k = 1 := by simp [transpose]
  have hr' : transpose j 2 k = i := involution ..
  refine ⟨(j,k),axes_mem _ _,?_⟩
  rw [radixTest,decide_eq_true_eq]
  simp only [normalize,exchange,hh,hk',hr',hg,hi,hj,List.map_cons,List.map_nil,hm]
  change True ∧ [transpose k 1 k,transpose k 1 k,transpose k 1 k,transpose k 1 k] = [1,1,1,1]
  rw [hr]; exact ⟨trivial,rfl⟩

def check (P : Rules) : Option Label :=
  if (Prune.letters 3).all (fun i => decide ((P i).length ≤ 2)) then some (classify P)
  else match (Prune.letters 3).find? (pairTest P) with
    | some e => some (sourceClass P e)
    | none => match axes.find? (radixTest P) with
      | some t => some (radixClass (normalize P t))
      | none => none

theorem check_sound {c : Label} (h : check P = some c) : HasClass P c := by
  unfold check at h
  split at h
  next hc =>
    cases h
    exact all_tables P (fun i => of_decide_eq_true
      (List.all_eq_true.mp hc i (Prune.mem_letters _)))
  next =>
    split at h
    next e he =>
      cases h
      exact source_correct (List.find?_some he)
    next =>
      split at h
      next t ht => cases h; exact radixTest_sound (List.find?_some ht)
      next => contradiction

theorem check_none (h : check P = none) :
    (∃ i, 2 < (P i).length) ∧
    (∀ e, ¬ (∀ i, i ≠ e → (P i).length = 2 ∧ e ∉ P i)) ∧
    ∀ i j, i ≠ j → P i = [j] → P j ≠ [i,i,i,i] := by
  unfold check at h
  split at h
  · contradiction
  next hc =>
    split at h
    · contradiction
    next hp =>
      split at h
      · contradiction
      next hr =>
        refine ⟨?_,fun e he => List.find?_eq_none.mp hp e (Prune.mem_letters e)
          (pairTest_iff.mpr he),?_⟩
        · apply Classical.byContradiction
          intro hn
          apply hc
          exact List.all_eq_true.mpr (fun i _ =>
            decide_eq_true (Nat.le_of_not_gt (fun hi => hn ⟨i,hi⟩)))
        · intro i j ne hi hj
          obtain ⟨t,ht,he⟩ := radixTest_complete ne hi hj
          exact List.find?_eq_none.mp hr _ ht he

end ClockSpectra.NonErase
