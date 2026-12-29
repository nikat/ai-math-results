import ClockSpectra.ProfileProof
import ClockSpectra.Binary

/-! Certification for one- and two-dimensional suffix spaces, with witnesses. -/
namespace ClockSpectra.Terminal
open Profile
abbrev L := List (Fin 3)

def atom (ν a : Bool) : Mask := prepend a (fun _ => ν && a)
def line (ν : Bool) : Label := if ν then .IV else .III
def plane (ν : Bool) : Label := if ν then .VI else .V

def Real (P : Rules) (m : Mask) : Prop := ∃ u : L, Realizes P (u.flatMap P) m
def Short (P : Rules) (m : Mask) (n : Nat) : Prop :=
  ∃ u : L, u.length ≤ n ∧ Realizes P (u.flatMap P) m

variable {P : Rules} {m k : Mask} {ν a b : Bool} {u v : L} {d j : Nat}

theorem atom_false (ν : Bool) : atom ν false = zero := by
  funext i
  cases i <;> simp [atom,prepend,zero]

theorem atom_sum (ν a b : Bool) : add (atom ν a) (atom ν b) = atom ν (a ^^ b) := by
  funext i
  cases i <;> simp [atom,prepend,add,Bool.and_xor_distrib_left]

theorem Real.step (h : Real P m) : Real P (shift m) := by
  obtain ⟨w,hw⟩ := h
  have ht := realizes_step hw false
  rw [sweep_stripe] at ht
  exact ⟨_,ht⟩

theorem Short.zero (P : Rules) (d : Nat) : Short P ClockSpectra.zero d :=
  ⟨[],Nat.zero_le _,realizes_nil P⟩

theorem Short.ofGen {i : Fin 3} (h : Realizes P (P i) m) : Short P m 1 :=
  ⟨[i],Nat.le_refl _,by simpa using h⟩

theorem Short.mono (h : Short P m d) (hd : d ≤ j) : Short P m j := by
  obtain ⟨w,hw,ht⟩ := h
  exact ⟨w,Nat.le_trans hw hd,ht⟩

theorem Short.plus (h : Short P m d) (g : Short P k j) : Short P (add m k) (d+j) := by
  obtain ⟨u,hu,ht⟩ := h
  obtain ⟨v,hv,hs⟩ := g
  refine ⟨u ++ v,by simp; omega,?_⟩
  rw [List.flatMap_append]; exact realizes_add ht hs

theorem Short.real (h : Short P m d) : Real P m := by
  obtain ⟨u,_,hu⟩ := h
  exact ⟨u,hu⟩

theorem mask_eq (m : Mask) : m = prepend (m 0) (shift m) := by funext i; cases i <;> rfl

theorem decideBy (he : P 2 = []) (c : Label)
    (up : ∀ m, Real P (shift m) → space c m)
    (lo : ∀ m, space c m → Short P (shift m) d) : Settled P c d := by
  have att (m : Mask) (h : space c m) : ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k := by
    obtain ⟨u,hu,ht⟩ := lo m h
    have h' := (length_with_eraser he (m 0) (shift m) (2*u.length + (m 0).toNat)).mpr
      ⟨u.length,rfl,u,rfl,ht⟩
    rw [← mask_eq] at h'
    exact ⟨_,by cases m 0 <;> simp <;> omega,h'⟩
  refine ⟨fun m => ⟨?_,fun hm => let ⟨k,_,hk⟩ := att m hm
                                (spectrum_iff_length ..).mpr ⟨k,hk⟩⟩,att⟩
  rintro ⟨w,hw⟩
  apply up
  have hs := realizes_step hw false
  rw [sweep_stripe] at hs
  exact ⟨_,hs⟩

theorem nullCase (he : P 2 = []) (h : ∀ m, Real P m → m 0 = false) : Settled P .II 9 := by
  apply decideBy he
  · intro m hm n
    change shift m n = false
    suffices ∀ k, Real P k → k n = false from this _ hm
    intro k hk
    induction n generalizing k with
    | zero => exact h k hk
    | succ n ih => exact ih _ hk.step
  · intro m hm
    rw [show shift m = zero from funext hm]
    exact Short.zero _ _

theorem line_iff (ν : Bool) (m : Mask) : space (line ν) m ↔ shift m = atom ν (m 1) := by
  cases ν
  · change (∀ i, m (i+2) = false) ↔ _
    constructor
    · intro h; funext i; cases i; rfl; exact h _
    · intro h i; exact congrFun h (i+1)
  · change (∀ i, m (i+2) = m (i+1)) ↔ _
    constructor
    · intro h; funext i; induction i with
      | zero => rfl
      | succ i ih =>
        have hg : m (i+1) = m 1 := by cases i <;> exact ih
        exact (h i).trans hg
    · intro h i
      have eq (n) : m (n+1) = m 1 := by
        cases n with
        | zero => rfl
        | succ n => exact congrFun h (n+1)
      exact (eq (i+1)).trans (eq i).symm

theorem lineCase (he : P 2 = []) (ht : Short P (atom ν true) 1)
    (h : ∀ m, Real P m → m 1 = (ν && m 0)) : Settled P (line ν) 9 := by
  apply decideBy he
  · intro m hm
    apply (line_iff ..).mpr
    have aux (k : Mask) (hk : Real P k) (n : Nat) : k (n+1) = (ν && k 0) := by
      induction n generalizing k with
      | zero => exact h k hk
      | succ n ih =>
        have hs := ih (shift k) hk.step
        change k (n+1+1) = (ν && k 1) at hs
        rw [hs,h k hk]
        cases ν <;> rfl
    funext i; cases i with
    | zero => rfl
    | succ n => exact aux (shift m) hm n
  · intro m hm
    rw [(line_iff ..).mp hm]
    cases m 1
    · rw [atom_false]; exact Short.zero _ _
    · exact ht.mono (by decide)

theorem plane_iff (ν : Bool) (m : Mask) :
    space (plane ν) m ↔ shift (shift m) = atom ν (m 2) := by
  cases ν; exact line_iff false (shift m); exact line_iff true (shift m)

theorem planeCase (he : P 2 = []) (ht : Short P (atom ν true) 1)
    (hw : Short P (prepend a (atom ν b)) d) (hd : d ≤ 8) (hind : b ≠ (ν && a))
    (up : ∀ m, Real P m → shift m = atom ν (m 1)) : Settled P (plane ν) 9 := by
  apply decideBy he
  · exact fun m hm => (plane_iff ..).mpr (up _ hm)
  intro m hm
  have hs (x : Bool) : Short P (atom ν x) 1 := by
    cases x
    · rw [atom_false]; exact Short.zero _ _
    · exact ht
  have hp (x y) : ∃ s : Bool, (x = s ∧ y = (ν && s)) ∨
      (x = (a ^^ s) ∧ y = (b ^^ (ν && s))) := by
    exact (by decide : ∀ a b ν x y : Bool, b ≠ (ν && a) →
      ∃ s : Bool, (x = s ∧ y = (ν && s)) ∨ (x = (a ^^ s) ∧ y = (b ^^ (ν && s))))
      _ _ _ _ _ hind
  conv => arg 2; rw [mask_eq (shift m), (plane_iff ..).mp hm]
  obtain ⟨s,h⟩ := hp (m 1) (m 2)
  change Short P (prepend (m 1) (atom ν (m 2))) _
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂,show prepend s (atom ν (ν && s)) = atom ν s by
      funext i; match i with
      | 0 | 1 => rfl
      | _+2 => cases ν <;> rfl]
    exact (hs s).mono (by decide)
  · rw [h₁,h₂,show prepend (a ^^ s) (atom ν (b ^^ (ν && s))) = add (prepend a (atom ν b)) (atom ν s) by
      funext i; match i with
      | 0 | 1 => rfl
      | _+2 => cases ν <;> rfl]
    exact (hw.plus (hs s)).mono (by omega)

end ClockSpectra.Terminal
