import MSSC.PackFixedKernel
import MSSC.PackSparseProbe

/-! For each certified design, choose the output role by rotating
the fixed integer plan. The coefficient bound is automatic. -/
namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open RAM.Flow.DonorK CyclicBank
variable {D : Design} {c digit : ℕ} (F : Fixed D c digit)

theorem binary : Sparse.Binary F.Z ∧ Sparse.Binary F.X ∧ Sparse.Binary F.Y := by
  have h (x y z) : (F.base.table.T.tensor x y z).natAbs ≤ 1 := by
    rw [LocalTensor.tensor]
    split <;> decide
  simp only [Sparse.Binary,F.free_roles.1,F.free_roles.2.1,F.free_roles.2.2]
  exact ⟨h,fun y z x => h x y z,fun z x y => h x y z⟩

theorem generate {I : Type} {S : Scope I} {f : I → F.Job} {H : I → ℕ}
    (enumerate : Sparse.Supply S f)
    (room : ∀ i, Sparse.Room F.Z (f i) (S.h i) (H i))
    (init : ∀ i j, j < 80 → S.data i j = 0) (heap : Poly S.n (fun i => (H i).log2)) :
    ∃ out, Write (S.grow H) out (fun i => time digit (2^F.base.phi) (f i)) ∧
      (∀ i j, j < S.h i ∨ last F.Z (f i) ≤ j → out i j = S.data i j) ∧
      Sparse.Probes ((S.grow H).update out) F.Z f :=
  enumerate.execute F.binary.1 room init heap

end
end MSSC.Edition2.Profile.Fixed
