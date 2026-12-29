import ClockSpectra.GeneralSameGrade

/-! The normalized two-copy recursion and division by powers of two.
For every nonzero central gap, the last iterate acts by integer translation.
This produces a finite partition for the original map by induction. -/
namespace ClockSpectra.Same

variable {f : Act} {d e : Int}

def chain (f : Act) (d e : Int) := Sections f false (f ⋆ T d ⋆ f) (T e)

private theorem T_congr {p q : Mask} {n : Nat} (h : ∀ i, i ≤ n → p i = q i)
    (j : Int) : T j p n = T j q n := by
  induction n generalizing p q j with
  | zero => rw [T,T,h 0 (by omega)]
  | succ n ih =>
    rw [T,T,h 0 (by omega)]
    exact ih (fun i hi => h (i+1) (by omega)) _

private theorem unique (j : Int)
    (h : Sections f true (f ⋆ T j) (T (j+1) ⋆ f)) : f = T (-2*j-1) := by
  let a := -2*j-1
  have sec : Sections (T a) true (T a ⋆ T j) (T (j+1) ⋆ T a) := by
    have he := T_sections a
    have hd : digit a = true := by simp [digit,a]; omega
    rw [hd,show a/2 = a+j by unfold a; omega,show (a+1)/2 = j+1+a by unfold a; omega] at he
    rw [T_add,T_add]
    exact he
  change f = T a
  funext p n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    obtain ⟨x,q,rfl⟩ : ∃ x q, p = prepend x q := by
      refine ⟨p 0,shift p,?_⟩; funext i; cases i <;> rfl
    rw [h,sec]
    cases n with
    | zero => rfl
    | succ n =>
      cases x
      · exact T_congr (fun i hi => ih i (by omega) q) j
      · exact ih n (by omega) (T (j+1) q)

theorem chain.grade (h : chain f d e) (hd : d ≠ 0) : Grade f (-d-e) := by
  suffices ∀ k : Nat, ∀ g : Act, ∀ b c : Int, b.natAbs ≤ k → b ≠ 0 →
      chain g b c → Grade g (-b-c) by
    exact this d.natAbs f d e (Nat.le_refl _) hd h
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro g b c hb hb' hg
    unfold chain at hg
    let W := g ⋆ T b ⋆ g
    have hs := (hg.join (T_sections b)).join hg
    have hw : Grade W (-b-c-c) := by
      cases hf : digit b <;> rw [hf] at hs <;> simp [digit] at hf <;>
        simp only [pick,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
          Bool.false_xor,Bool.xor_false] at hs
      · rw [T_add,T_add] at hs
        have rec' : chain W (b/2) (c+(b+1)/2+c) := hs
        exact (ih W (b/2) _ (by omega) (by omega) rec').reindex (by omega)
      · have sec : Sections W true (W ⋆ T (b/2+c)) (T (b/2+c+1) ⋆ W) := by
          rw [show b/2+c+1 = c+(b+1)/2 by omega,← T_add,← T_add]
          exact hs
        rw [unique _ sec]
        exact (Grade.unit _).reindex (by omega)
    exact (Grade.node hg hw (.unit _)).reindex (by omega)

end ClockSpectra.Same
