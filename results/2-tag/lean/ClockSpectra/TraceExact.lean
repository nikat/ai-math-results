import ClockSpectra.TraceFive

/-!
# Least prefix length deciding parity of a fixing token product

The theorem applies to every placement of the copying symbols subject
only to keeping the repeated source in one stripe.
-/
namespace ClockSpectra.Trace
variable {P : Rules} {a b d : Nat}

private theorem odd_zero (P : Rules) : OddFix P 0 := ⟨[0],rfl,rfl⟩

private theorem one {i : Fin 3} (h : (P i).length%2=0) : OddFix P 1 := by
  refine ⟨[i],rfl,?_⟩
  simp [fixes,parity,h]

theorem depth_witness (h : Pattern P a b) (mat : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1))
    (hp : Paired P a) : OddFix P (depth a (extraA P) (extraB P) - 1) := by
  unfold depth
  split
  · exact odd_zero P
  rcases mat with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [ite_true]
    split
    · apply one (i := 0)
      unfold extraA extraB at *
      omega
    split
    · have hs := shortA h hp (by assumption) (by omega)
      split <;> split at hs <;> first | contradiction | exact hs
    · exact fiveA h (by omega) (by omega)
  · simp only [show ¬ 2=1 by decide,ite_false]
    split
    · apply one (i := 0)
      unfold extraA extraB at *
      omega
    split
    · have hs := shortB h hp (by assumption) (by omega)
      split <;> split at hs <;> first | contradiction | exact hs
    · exact fiveB h (by omega) (by omega)

/-- An odd product fixing the first d levels exists exactly below the
threshold given by the two source lengths modulo four. -/
theorem depth_exact (h : Pattern P a b) (mat : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1))
    (hp : Paired P a) (d : Nat) :
    (∀ w : Word, (∀ p, p.length ≤ d → feed P (w.flatMap P) p = p) → w.length%2 = 0) ↔
      depth a (extraA P) (extraB P) ≤ d := by
  constructor
  · intro he
    by_cases hn : depth a (extraA P) (extraB P) ≤ d
    · exact hn
    obtain ⟨w,hw,hf⟩ := depth_witness h mat hp
    have hz := he w (fun p hq => (fixes_iff ..).mp hf p (by omega))
    omega
  · intro hd w hw
    exact finite_even h mat hp w (fun p hq => hw p (Nat.le_trans hq hd))

/-- The table of eight worst-case bounds only needs the parities. -/
theorem uniform_bound (h : Pattern P a b) (mat : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1)) :
    depth a (extraA P) (extraB P) ≤ uniformDepth (a == 1) (parity (P 0)) (parity (P 1)) := by
  have ha := length_counts (P 0)
  have hb := length_counts (P 1)
  have := h.aa
  have := h.ba
  have := h.pos
  unfold depth uniformDepth parity extraA extraB
  rcases mat with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;>
    (repeat' first | omega | split)

end ClockSpectra.Trace
