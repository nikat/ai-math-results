import HeapBounds.PosteriorCost

/-! Splitting the conditional price does not itself pay for a test.
When the program compares the roots, each branch pays exactly one. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


namespace Target
open Forest
variable {d : Target} {f g : Forest} {p q : Prog} {x y : ℕ} {a b : ℝ} {c : Ctx}

theorem split (m : Prob)
    (mass : m.val = ((f.size:ℝ)+1)/(f.size+1+(g.size+1)))
    (h : d.Paid (c.plug (win x y f g)) p a)
    (k : d.Paid (c.plug (win y x g f)) p b) :
    d.Paid (c.plug (race x y f g)) p (m.combine a b) := by
  intro lab
  let T := ranks d.n (c.plug (race x y f g))
  let E := fun σ : Ranks d.n => value σ x > value σ y
  have r := h ((c.perm (win_perm x y f g)).trans lab)
  have s := k ((c.perm ((win_perm y x g f).trans (comm _ _).perm)).trans lab)
  have count := win_mass c x y f g lab
  rw [Forest.wins] at r count
  rw [loses _ _ _ _ _ lab] at s
  have u : (T.filter E).card + (T.filter (fun σ => ¬ E σ)).card = T.card := Finset.card_filter_add_card_filter_not E
  constructor
  · intro σ hσ
    by_cases e : E σ
    · exact r.1 σ (mem_filter.mpr ⟨hσ,e⟩)
    · exact s.1 σ (mem_filter.mpr ⟨hσ,e⟩)
  · have a₁ : ((T.filter E).card:ℝ) = m.val * T.card := by
      rw [mass,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
      exact_mod_cast count
    have a₂ : ((T.filter (fun σ => ¬ E σ)).card:ℝ) = (1-m.val)*T.card := by
      have e : ((T.filter E).card:ℝ) + (T.filter (fun σ => ¬ E σ)).card = T.card := by
        exact_mod_cast u
      rw [a₁] at e
      linarith
    rw [← Finset.sum_filter_add_sum_filter_not T E, r.2,s.2]
    change ((T.filter E).card:ℝ)*a + (T.filter (fun σ => ¬ E σ)).card*b =
      T.card*m.combine a b
    rw [a₁,a₂,Prob.combine]
    ring

theorem first (h : d.Paid (c.plug (win x y f g)) p a) (q : Prog) :
    d.Paid (c.plug (win x y f g)) (greater x y p q) (a+1) := by
  apply h.gt (c.subset _ (by simp [win,keys])) (c.subset _ (by simp [win,keys]))
  intro v hv
  exact ((win_eq _ _ _ _ _).mp (c.inside hv)).2

theorem second (h : d.Paid (c.plug (win y x g f)) q b) (p : Prog) :
    d.Paid (c.plug (win y x g f)) (greater x y p q) (b+1) := by
  apply h.le (c.subset _ (by simp [win,keys])) (c.subset _ (by simp [win,keys]))
  intro v hv
  exact ((win_eq _ _ _ _ _).mp (c.inside hv)).2

theorem compare (m : Prob)
    (mass : m.val = ((f.size:ℝ)+1)/(f.size+1+(g.size+1)))
    (h : d.Paid (c.plug (win x y f g)) p a)
    (k : d.Paid (c.plug (win y x g f)) q b) :
    d.Paid (c.plug (race x y f g)) (greater x y p q) (m.combine a b + 1) := by
  apply (split m mass (first h q) (second k p)).change
  unfold Prob.combine
  ring

theorem fair (eq : f.size = g.size)
    (h : d.Paid (c.plug (win x y f g)) p a)
    (k : d.Paid (c.plug (win y x g f)) q b) :
    d.Paid (c.plug (race x y f g)) (greater x y p q) (Prob.half.combine a b + 1) := by
  apply compare Prob.half _ h k
  rw [eq]
  simp only [Prob.half,Prob.reciprocal]
  push_cast
  field_simp
  ring

end Target

end
end HeapBounds.Upper
