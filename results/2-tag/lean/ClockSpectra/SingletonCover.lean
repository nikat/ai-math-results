import ClockSpectra.SingletonCoverSource

/-!
# Exhaustion of nonclosed critical singletons

The lower pair is either reducible, of odd determinant, or the radix
pair. Only the cases with a parent or two sources can require the
periodic displacement algorithm supplied in the final hypothesis.
-/
namespace ClockSpectra.Decision.SingletonCover
open Profile
variable {P : Rules} {i j k : Letter}

theorem Context.terminalPair (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hj : i ∉ P j) (hk : i ∉ P k)
    (hu : (P j).count j ≤ 1) (ht : j ∉ P k) : False := by
  have hc := h.terminal t hk ht
  have he := h.even t hi hj hk
  have hn : j ∉ P j := by
    intro hm
    have hh : (P j).count j=1 := Nat.le_antisymm hu (List.count_pos_iff.mpr hm)
    rw [hh,hc,List.count_eq_zero_of_not_mem (by simpa using t.jk : j ∉ [k])] at he
    exact he (by simp)
  have hx := all_eq (P j) k (by
    intro x hx
    rcases t.cover x with rfl|rfl|rfl
    · contradiction
    · contradiction
    · rfl)
  have hl := congrArg List.length hx
  rw [List.length_replicate] at hl
  obtain ⟨c,hd⟩ := Singleton.analyze_complete t.cover
    (show Singleton.eligible P i j k from
      ⟨hi,h.longer hi,hc,List.length_pos_iff.mpr (h.nonempty j),.inl (by rw [hl];exact hx)⟩)
  rw [h.noSingleton] at hd
  contradiction

theorem even_pair {a b c d : Nat} (ha : a ≤ 1) (hd : d ≤ 1)
    (hb : 0 < b) (hc : 0 < c) (hp : b*c < (2-a)*(2-d))
    (he : ((a:Int)*(d:Int) - (b:Int)*(c:Int))%2 ≠ 1) :
    a=0 ∧ d=0 ∧ ((b=1 ∧ c=2) ∨ (b=2 ∧ c=1)) := by
  rw [←Int.natCast_mul,←Int.natCast_mul] at he
  have hp' := Nat.mul_pos hb hc
  have ht : a=0 ∧ d=0 ∧ b*c=2 := by
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> omega
  refine ⟨ht.1,ht.2.1,?_⟩
  have h := Nat.le_mul_of_pos_right b hc
  rcases (show b=1 ∨ b=2 by omega) with rfl|rfl <;> omega

theorem cross_pure (t : Triple i j k) (hj : i ∉ P j) (hu : (P j).count j=0) :
    P j=List.replicate ((P j).count k) k := by
  apply all_eq
  intro x hx
  rcases t.cover x with rfl|rfl|rfl
  · contradiction
  · have := List.count_pos_iff.mpr hx
    omega
  · rfl

theorem Context.lower (h : Context P) (t : Triple i j k)
    (hi : (P i).count i=2) (hj : i ∉ P j) (hk : i ∉ P k)
    (hu : (P j).count j ≤ 1) (hv : (P k).count k ≤ 1) : False := by
  by_cases h₁ : j ∈ P k
  · by_cases h₂ : k ∈ P j
    · have hc := List.count_pos_iff.mpr h₁
      have hb := List.count_pos_iff.mpr h₂
      have hp : (P j).count k * (P k).count j < (2-(P j).count j)*(2-(P k).count k) := by
        apply Nat.lt_of_le_of_ne (h.proper.2 _ _ t.jk)
        intro he
        apply h.noPair j k
        refine ⟨t.jk,?_,?_,hu,hv,hb,hc,he⟩
        · intro x hx
          exact (t.cover x).resolve_left (by intro e;rw [e] at hx;contradiction)
        · intro x hx
          exact Or.symm ((t.cover x).resolve_left (by intro e;rw [e] at hx;contradiction))
      obtain ⟨a,d,bc⟩ := even_pair hu hv hb hc hp (h.even t hi hj hk)
      have ej := cross_pure t hj a
      have ek := cross_pure t.swap hk d
      rcases bc with ⟨b,c⟩|⟨b,c⟩ <;> rw [b] at ej <;> rw [c] at ek
      · exact h.no_radix t hi ej ek
      · exact h.no_radix t.swap hi ek ej
    · exact h.terminalPair t.swap hi hk hj hv h₂
  · exact h.terminalPair t hi hj hk hu h₁

theorem Context.noDouble (h : Context P) (i : Letter) : (P i).count i ≠ 2 := by
  intro hi
  obtain ⟨k,ne,hk⟩ := h.feeds hi
  have ex : ∀ a c : Letter, a ≠ c → ∃ b, a ≠ b ∧ b ≠ c := by decide
  obtain ⟨j,ij,jk⟩ := ex _ _ ne
  have t : Triple i j k := ⟨ij,ne,jk⟩
  have hb : (P k).count k ≤ 2 := h.proper.1 _
  have hv : (P k).count k ≤ 1 := by
    by_cases he : (P k).count k=2
    · exact False.elim (h.no_link ne hi he hk)
    · omega
  exact h.lower t hi (h.no_incoming t hi hk) (h.no_return ne hi hk) (h.single t hi hk) hv

theorem noDouble (hs : solve P = none)
    (ho : ∀ i j, OddGeneral.check (NonErase.normalize P (i,j)) = false)
    (hr : ∀ i j, RadixGeneral.check (NonErase.normalize P (i,j)) = false)
    (hp : ∀ i j, let Q := NonErase.normalize P (i,j)
      Extra.sourceTest Q 0 1=true → ((Q 1).count 1=0 ∨ Extra.sourceTest Q 1 0=true) → False) :
    ∀ i, (P i).count i ≠ 2 := by
  have he := unresolved hs
  simp only [solve,main,basic,thenTry_none] at hs
  have hpr : Prune.recognize P=none := hs.1.2.1
  have hd : Prune.removeOne P=none := by
    unfold Prune.recognize at hpr
    split at hpr
    · contradiction
    split at hpr
    · contradiction
    cases hd : Prune.removeOne P with
    | none => rfl
    | some i => simp [hd] at hpr
  exact Context.noDouble ⟨he,hd,ho,hr,hp⟩

end ClockSpectra.Decision.SingletonCover
