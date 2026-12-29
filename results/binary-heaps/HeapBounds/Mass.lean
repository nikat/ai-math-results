import HeapBounds.Sparse

/-! The five Boolean equalities are inputs. The conversion from successful
computations to exact Tally values is verified in Lean. -/
namespace HeapBounds.Truncation.Routing.Sparse

def massTest (k digits lost : ℕ) : Bool :=
  decide (((sparseRun k digits).map Prod.snd).sum + lost = 2^112)

def allTests : Bool :=
  massTest 5 14 7665583772318691064917 &&
  massTest 5 13 19332856664213846490325 &&
  massTest 6 13 15870668322334096112750 &&
  massTest 7 13 9598981455230931084015 &&
  massTest 8 13 8993434995845859352777

noncomputable section

def tallyOfTest {k digits lost : ℕ} {d : ℝ} (hd : d = (lost : ℝ))
    (test : massTest k digits lost = true) : Tally k digits d := by
  apply toTally
  have h : ((sparseRun k digits).map Prod.snd).sum + lost = 2^112 :=
    of_decide_eq_true test
  rw [hd]
  exact_mod_cast h

structure Tallies where
  base : Tally 5 14 massR
  at5 : Tally 5 13 mass5
  at6 : Tally 6 13 mass6
  at7 : Tally 7 13 mass7
  at8 : Tally 8 13 mass8

def fromTests (ok : allTests = true) : Tallies := by
  simp only [allTests,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
  exact ⟨tallyOfTest (by norm_num [massR]) a,
    tallyOfTest (by norm_num [mass5]) b,
    tallyOfTest (by norm_num [mass6]) c,
    tallyOfTest (by norm_num [mass7]) d,
    tallyOfTest (by norm_num [mass8]) e⟩

end
end HeapBounds.Truncation.Routing.Sparse

#print axioms HeapBounds.Truncation.Routing.Sparse.fromTests
