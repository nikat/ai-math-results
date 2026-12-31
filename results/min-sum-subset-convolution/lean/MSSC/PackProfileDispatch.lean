import MSSC.PackProfileExec
import MSSC.PackDispatchRun

/-! The complete row dispatch of an order supplied by the
profile cover. Auxiliary coordinates have uniform integer widths. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
variable {D : Design} (s : Sample D)

def dispatch (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    Dense.Dispatch s.sheet :=
  ⟨s.pattern slots ok u,s.saved,rfl⟩

theorem dispatch_cuts (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    (s.dispatch slots ok u).v.cutCount = s.K := by
  change Covering.Quota.ways (s.X+s.Y) s.X * s.sheet.cuts^s.b = _
  rw [s.cuts_eq]
  rfl

theorem dispatch_cells (slots : List ℕ) (ok : (List.range s.n).Perm slots) (u : ℕ) :
    (s.dispatch slots ok u).v.cellCount ≤ s.C * s.cuts.length^s.b := by
  change Masks.Cell.count (s.I+s.J+s.Z) s.I s.J * s.sheet.cells^s.b * s.S ≤ _
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Masks.Cell.count_bound ..) (Nat.pow_le_pow_left s.cell_cap _))) ?_
  change s.pre * (s.cuts.length*s.left)^s.b * s.S ≤ _
  rw [Nat.mul_pow,C]
  exact Nat.le_of_eq (by ac_rfl)

end
end MSSC.Edition2.Profile.Sample
