import ClockSpectra.CriticalTerminalPair
import ClockSpectra.CriticalTerminalOpposite

/-!
# Classification for two upper copies and a terminal lower rule

The tests use physical sections directly. Detect a same-input pair by
asking whether either sweep of the active block reproduces two copies
of it. In the complementary case every sweep produces the active and
inactive blocks in some order. The latter are distinguishable because
the inactive block has two empty children.
-/

namespace ClockSpectra.CriticalTerminal
open Profile Terminal
variable {P : Rules} {z : Bool}

structure Active (P : Rules) (z : Bool) : Prop extends Shape P where
  active : (stripe z (P 0)).count 0 = 2
  inactive : (stripe (!z) (P 0)).count 0 = 0

theorem active_ne (h : Active P z) : C P z ≠ [] := by
  have ha := List.count_pos_iff.mp (show (stripe z (P 0)).count 0 > 0 by rw [h.active]; decide)
  have hr := List.count_pos_iff.mp (show (P 0).count 0 > 0 by rw [h.upper]; decide)
  rw [C,sweep_stripe]
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨0,ha,hr⟩)

theorem dead (h : Active P z) : ∀ x, sweep P x (C P (!z)) = [] := by
  rw [C,sweep_stripe]
  exact step_zero h.toShape h.inactive

theorem alternative (h : Active P z) :
    Sync P (C P z) (C P (!z)) ∨ Cross P (C P z) (C P (!z)) := by
  obtain ⟨a,b,hab⟩ := step_two h.toShape h.active
  have he (x : Bool) : sweep P x (C P z) = C P (x ^^ a) ++ C P (x ^^ b) := by
    rw [C,sweep_stripe P z]
    exact hab x
  by_cases hx : a = b
  · subst b
    exact .inl ⟨z ^^ a, by rw [he]; cases z <;> cases a <;> rfl,
      by rw [he]; cases z <;> cases a <;> rfl⟩
  · right
    intro x
    rw [he]
    rcases (show ((x ^^ a) = z ∧ (x ^^ b) = !z) ∨
        ((x ^^ a) = !z ∧ (x ^^ b) = z) from
      (by decide : ∀ a b x z : Bool, a ≠ b → ((x ^^ a) = z ∧ (x ^^ b) = !z) ∨
        ((x ^^ a) = !z ∧ (x ^^ b) = z)) _ _ _ _ hx) with ⟨e,f⟩|⟨e,f⟩
    · exact .inl (by rw [e,f])
    · exact .inr (by rw [e,f])

theorem even_roots (h : Active P z) (ht : parity (P 1) = false) (x : Bool) :
    parity (C P x) = false := by
  have he : (stripe x (P 0)).count 0 = 0 ∨ (stripe x (P 0)).count 0 = 2 := by
    rcases (show x = z ∨ x = !z by cases x <;> cases z <;> decide) with rfl|rfl
    · exact .inr h.active
    · exact .inl h.inactive
  rw [C,sweep_stripe,lower_even h.toShape ht]
  rcases he with e|e <;> rw [e] <;> rfl

def simpleClass (P : Rules) : Label :=
  if parity (P 1) then above P 0 false
  else if parity (P 0) then .III else .II

theorem simple (h : Active P z) (ha : Atomic P false (C P z)) :
    Settled P (simpleClass P) 9 := by
  have hv := dead_atomic P _ (dead h)
  have hs : Simple P false (P 0) := by
    intro x
    rcases (show x = z ∨ x = !z by cases x <;> cases z <;> decide) with rfl|rfl
    · exact ha
    · exact hv
  have hl := lower h.toShape
  unfold Atomic at hl
  unfold simpleClass
  cases ht : parity (P 1) with
  | true =>
    rw [ht] at hl
    apply simple_case h.erase (i := 0) (j := 1) (by decide) hl hs
    intro x
    rw [nil_lower h.toShape]
    exact atomic_nil _ _
  | false =>
    rw [ht,atom_false] at hl
    have hr : Atomic P false (P 0) := by
      refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
      have hx := hs x
      unfold Atomic at hx
      rw [show parity (sweep P x (P 0)) = false from even_roots h ht x,atom_false] at hx
      exact hx
    cases hp : parity (P 0)
    · unfold Atomic at hr
      rw [hp,atom_false] at hr
      exact all_silent h.toShape hr hl
    · have hr' := hr
      unfold Atomic at hr'
      rw [hp] at hr'
      apply uniform_line (ν := false) h.erase (Short.ofGen hr')
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact hr
      · exact lower h.toShape
      · rw [h.erase];exact atomic_nil _ _


theorem alternating_plane (h : Active P z) (hc : Cross P (C P z) (C P (!z)))
    (hn : parity (C P z) ≠ parity (C P (!z))) : Settled P .VI 9 := by
  have ht : parity (P 1) = true := by
    cases he : parity (P 1)
    · exact (hn ((even_roots h he _).trans (even_roots h he _).symm)).elim
    · rfl
  have hw (x) : Realizes P (C P x ++ C P (!x)) (atom true true) := by
    have he : atom true true = fun _ => (parity (C P z) ^^ parity (C P (!z))) := by
      rw [show (parity (C P z) ^^ parity (C P (!z))) = true from
        (by decide : ∀ a b : Bool, a ≠ b → (a ^^ b) = true) _ _ hn]
      funext i; cases i <;> rfl
    rw [he]
    apply cross_pairs hc (dead h)
    rcases (show x = z ∨ x = !z by cases x <;> cases z <;> decide) with rfl|rfl
    · exact .inl rfl
    · exact .inr (by rw [Bool.not_not])
  have short : Short P (prepend (!(parity (P 0))) (atom true true)) 3 := by
    cases hr : parity (P 0)
    · refine ⟨[0,1,0],by decide,?_⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      refine realizes_iff.mpr ⟨by simp [parity_append,hr,ht,prepend],fun x => ?_⟩
      rw [sweep_append,sweep_append,nil_lower h.toShape,List.nil_append,hr,ht,
        Bool.xor_false,Bool.xor_true]
      exact hw x
    · refine ⟨[0,0],by decide,?_⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      refine realizes_iff.mpr ⟨by simp [parity_append,hr,prepend],fun x => ?_⟩
      rw [sweep_append,hr,Bool.xor_true]
      exact hw x
  exact planeVI h.toShape ht short (by decide)

def sameClass (P : Rules) (z : Bool) : Label :=
  if doubles P (C P z) then
    if parity (C P z) then simpleClass P else deleted P 0
  else if parity (C P z) = parity (C P (!z)) then simpleClass P else .VI

theorem same (h : Active P z) : Settled P (sameClass P z) 9 := by
  unfold sameClass
  rcases alternative h with hs|hc
  · rw [sync_doubles hs,ite_eq_left rfl]
    cases hp : parity (C P z)
    · apply deleted_case h.erase (i := 0)
      rintro ⟨M,hM⟩
      apply growth hp (active_ne h) hs
      exact ⟨M,fun xs => by
        simpa [run,sweep,C] using hM (false::z::xs)⟩
    · exact simple h (sync_atomic hs hp (dead h))
  · rw [cross_doubles hc (active_ne h) (dead h),ite_eq_right (by decide)]
    split
    next hp => exact simple h (cross_atomic hc hp (dead h))
    next hp => exact alternating_plane h hc hp

def classify (P : Rules) : Label :=
  let n := (stripe false (P 0)).count 0
  if n = 1 then oppositeClass P else sameClass P (decide (n = 0))

theorem settled (P : Rules) (he : P 2 = []) (hl : 0 ∉ P 1) (hb : (P 1).count 1 = 0)
    (hu : (P 0).count 0 = 2) : Settled P (classify P) 9 := by
  have h : Shape P := ⟨he,hl,hb,hu⟩
  have hs := Binary.count_stripe 0 (P 0)
  unfold classify
  dsimp only
  split
  next ho => exact opposite h ho
  next hn =>
    by_cases hm : (stripe false (P 0)).count 0 = 0
    · rw [decide_eq_true hm]
      exact same (z := true) ⟨h,by omega,hm⟩
    · rw [decide_eq_false hm]
      exact same (z := false) ⟨h,by omega,by simp; omega⟩

end ClockSpectra.CriticalTerminal
