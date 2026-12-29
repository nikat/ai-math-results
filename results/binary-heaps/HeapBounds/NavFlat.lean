import HeapBounds.NavStack

/-! Arbitrary lists of input groups and fresh root positions. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


namespace Crown
variable {b : Band}

theorem arrange (d : ℕ) (xs : List ℕ) (gs : List b.l.Group)
    (hx : xs.length = 2^d-1) (hg : gs.length = 2^d) :
    ∃ s : Crown b d, s.roots = xs ∧ s.groups = gs := by
  induction d generalizing xs gs with
  | zero =>
    have h := List.length_eq_one_iff.mp (show gs.length = 1 by simpa using hg)
    obtain ⟨g,rfl⟩ := h
    simp at hx
    exact ⟨.leaf g,hx.symm,rfl⟩
  | succ d ih =>
    have h : 0 < 2^d := by positivity
    rw [pow_succ] at hx hg
    cases xs with
    | nil => simp only [List.length_nil] at hx; omega
    | cons x xs =>
      rw [List.length_cons] at hx
      obtain ⟨s,hr,hl⟩ := ih (xs.take (2^d-1)) (gs.take (2^d))
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
      obtain ⟨t,kr,kl⟩ := ih (xs.drop (2^d-1)) (gs.drop (2^d))
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      exact ⟨.join x s t,by simp [roots,hr,kr],by simp [groups,hl,kl]⟩

end Crown
namespace Band

def program (b : Band) (d : ℕ) (xs : List ℕ) (gs : List b.l.Group)
    (hx : xs.length = 2^d-1) (hg : gs.length = 2^d) :=
  (Crown.arrange d xs gs hx hg).choose.output

theorem price (b : Band) (d : ℕ) (xs : List ℕ) (gs : List b.l.Group)
    (hx : xs.length = 2^d-1) (hg : gs.length = 2^d) :
    (target (b.k+d+1) (2^(b.k+d+1)-1)).Paid
      (.pair (stack (xs.map single)) (stack (gs.map b.l.full))) (b.program d xs gs hx hg)
      (fixed (b.k+d)*2^(b.k+d+1) + (gs.map (b.shift d)).sum) := by
  let s := (Crown.arrange d xs gs hx hg).choose
  obtain ⟨h,g⟩ : s.roots = xs ∧ s.groups = gs := (Crown.arrange d xs gs hx hg).choose_spec
  have q := s.invoice.convert s.separate
  have e : Layout.debit (b.k+d) 0 = fixed (b.k+d) * 2^(b.k+d+1) := by
    let i := b.k+d-5
    have := (Nav.normalized i)
    rw [show i+6 = b.k+d+1 by dsimp [i]; have := b.hk; omega,
      show i+5 = b.k+d by dsimp [i]; have := b.hk; omega] at this
    exact (div_eq_iff (by positivity)).mp this
  rw [Crown.price_sum,g,h,e] at q
  exact q

#print axioms price
end Band
end
end HeapBounds.Upper
