import ClockSpectra.Extremum
import ClockSpectra.CapParity
import ClockSpectra.CapUpper
import ClockSpectra.CapAdder
import ClockSpectra.CapPositive

/-! A verified partial classifier and the complete check at caps one and two. -/
namespace ClockSpectra.Cost

def isAdder (P : Rules) (a b : Fin 3) : Bool :=
  (P a == [a]) && ((P b == [a,2]) || (P b == [2,a]))

def trivialTest (P : Rules) : Bool :=
  obstructed P || thirdTest P || isAdder P 0 1 || isAdder P 1 0

def twoTest (P : Rules) (d : Nat) : Bool :=
  dies P && [false,true].all fun a => [false,true].all fun b => positive P d a b

def pulseTest (P : Rules) (d : Nat) : Bool :=
  positive P d true false || (decide (1 ≤ d) && [0,1,2].any fun i =>
    [0,1,2].any fun j => (P i == [j]) && !(parity (P j)) &&
      [false,true].all fun x => (sweep P x (P j) == []) || (sweep P x (P j) == P j))

def recognize (P : Rules) (d : Nat) : Option Label :=
  if trivialTest P then some .II
  else if childTest P && pulseTest P d then some .III
  else if twoTest P d then some .V
  else none

def checkCap (L d : Nat) : Bool :=
  (words L).all fun u => (words L).all fun v => (recognize (pair u v) d).isSome


private theorem only_zero (P : Rules) (he : P 2 = []) (h : trivialTest P = true)
    {m : Mask} {n : Nat} (ht : TokenLength P m n) : m = zero := by
  simp only [trivialTest,isAdder,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ((hp|hp)|⟨h₁,h₂⟩)|⟨h₁,h₂⟩
  · exact parity_case P hp ht
  · exact third_case P hp ht
  · exact adder_case P 0 1 2 (by decide) h₁ h₂ he ht
  · exact adder_case P 1 0 2 (by decide) h₁ h₂ he ht

set_option maxHeartbeats 1500000 in
theorem checked_small : checkCap 1 3 = true ∧ checkCap 2 4 = true := by decide +kernel


private theorem pulseOfTest (P : Rules) (d : Nat) (h : pulseTest P d = true) :
    ∃ n, n ≤ d ∧ TokenLength P pulse n := by
  rcases Bool.or_eq_true_iff.mp h with hp|hp
  · have he : prepend false zero = zero := by funext i; cases i <;> rfl
    have hs := positive_spec P d true false hp
    rw [he] at hs
    exact hs
  obtain ⟨hd,hi⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨i,_,hj⟩ := List.any_eq_true.mp hi
  obtain ⟨j,_,h⟩ := List.any_eq_true.mp hj
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨hi',hj'⟩,hs⟩ := h
  have stay (xs : List Bool) : run P (P j) xs = [] ∨ run P (P j) xs = P j := by
    induction xs with
    | nil => exact .inr rfl
    | cons x xs ih =>
      rw [run]
      rcases hs x (by cases x <;> simp) with hx|hx
      · rw [hx]; exact .inl (run_nil_word P xs)
      · rw [hx]; exact ih
  have hz : Realizes P (P j) zero := by
    refine ⟨⟨(P j).length,fun xs => ?_⟩,fun xs => ?_⟩
    · rcases stay xs with hx|hx <;> simp [hx]
    · rcases stay xs with hx|hx <;> simp [zero,hx,hj']
  refine ⟨1,of_decide_eq_true hd,[i],rfl,?_⟩
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hi']
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  cases x
  · simpa [sweep] using (show Realizes P (P j) (shift pulse) from hz)
  · exact realizes_nil P


/-- Any successful certificate gives an exact class and witnesses for
every admissible mask. Failure carries no negative information. -/
theorem recognize_sound (P : Rules) (he : P 2 = []) (d : Nat) {c : Label}
    (h : recognize P d = some c) :
    HasClass P c ∧ ∀ m, space c m → ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k := by
  suffices (∀ m n, ProgramLength P m n → space c m) ∧
      (∀ m, space c m → ∃ j, j ≤ d ∧ TokenLength P (shift m) j) by
    obtain ⟨upper,lower⟩ := this
    have att (m) (hm : space c m) : ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k := by
      obtain ⟨j,hj,ht⟩ := lower m hm
      have reg : prepend (m 0) (shift m) = m := by funext n; cases n <;> rfl
      have hw := (length_with_eraser he (m 0) (shift m) (2*j+(m 0).toNat)).mpr ⟨j,rfl,ht⟩
      rw [reg] at hw
      exact ⟨_,by cases m 0 <;> simp <;> omega,hw⟩
    refine ⟨fun m => ?_,att⟩
    rw [spectrum_iff_length]
    exact ⟨fun ⟨n,hn⟩ => upper _ n hn,fun hm => let ⟨k,_,hk⟩ := att m hm; ⟨k,hk⟩⟩
  have tail (m n) (hw : ProgramLength P m n) : ∃ j, TokenLength P (shift m) j :=
    (suffix_member_iff ..).mp ⟨_,(spectrum_iff_length ..).mpr ⟨_,hw⟩,rfl⟩
  unfold recognize at h
  split at h
  next h0 =>
    cases h
    constructor
    · intro m n hn
      obtain ⟨j,hj⟩ := tail m n hn
      exact fun k => congrFun (only_zero P he h0 hj) k
    · intro m hm
      rw [show shift m = zero from funext hm]
      exact ⟨0,by omega,identity_length_zero P⟩
  next =>
    split at h
    next h1 =>
      cases h
      obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp h1
      constructor
      · intro m n hn
        obtain ⟨j,hj⟩ := tail m n hn
        exact fun k => congrFun (child_case P hc hj) k
      · intro m hm
        cases hx : m 1
        · have eq : shift m = zero := by
            funext i
            cases i with
            | zero => exact hx
            | succ i => exact hm i
          rw [eq]
          exact ⟨0,by omega,identity_length_zero P⟩
        · have eq : shift m = pulse := by
            funext i
            cases i with
            | zero => exact hx
            | succ i => exact hm i
          rw [eq]
          exact pulseOfTest P d hp
    next =>
      split at h
      next h2 =>
        cases h
        obtain ⟨hd,ha⟩ := Bool.and_eq_true_iff.mp h2
        constructor
        · intro m n hn
          obtain ⟨j,hj⟩ := tail m n hn
          exact fun k => congrFun (dies_spec P hd hj) k
        · intro m hm
          have eq : shift m = prepend (m 1) (prepend (m 2) zero) := by
            funext i
            match i with
            | 0 | 1 => rfl
            | i+2 => exact hm i
          rw [eq]
          have mem : ∀ x : Bool, x ∈ [false,true] := by decide
          exact positive_spec P d _ _ (List.all_eq_true.mp
            (List.all_eq_true.mp ha _ (mem _)) _ (mem _))
      next => contradiction


theorem checkCap_sound {L d : Nat} (h : checkCap L d = true)
    (P : Rules) (hc : Capped L P) :
    ∃ c, recognize P d = some c ∧ HasClass P c ∧
      ∀ m, space c m → ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k := by
  have he : pair (P 0) (P 1) = P := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rfl
    · rfl
    · exact hc.1.symm
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ (in_words (hc.2 0))) _
    (in_words (hc.2 1))
  rw [he] at ok
  cases hr : recognize P d with
  | none => simp [hr] at ok
  | some c => exact ⟨c,rfl,recognize_sound P hc.1 d hr⟩

theorem worst_upper {L d : Nat} (h : checkCap L d = true) : worst L ≤ 2*d + 1 := by
  obtain ⟨P,m,hc,hm⟩ := (worst_spec L).1
  obtain ⟨c,_,hc',hw⟩ := checkCap_sound h P hc
  obtain ⟨k,hk,ha⟩ := hw m ((hc' m).mp ((spectrum_iff_length ..).mpr ⟨_,hm.1⟩))
  exact Nat.le_trans (hm.2 _ ha) hk

/-- Executable class selection for all 169 tables with the designated eraser. -/
def classifySmall (P : Rules) : Label := (recognize P 4).getD .I

theorem classifySmall_correct (P : Rules) (hc : Capped 2 P) :
    HasClass P (classifySmall P) := by
  obtain ⟨c,h,hc',_⟩ := checkCap_sound checked_small.2 P hc
  simpa [classifySmall,h] using hc'

end ClockSpectra.Cost
