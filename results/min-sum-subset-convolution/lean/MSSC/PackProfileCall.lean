import MSSC.PackProfileParcel
import MSSC.PackDenseExecute

/-! The compiled call for every batch of a selected profile. Both
streams are made on the RAM, at the actual frequencies of the
integer plan. The heap mark and probe method are conclusions. -/
namespace MSSC.Edition2.Profile.Fixed.Batch
noncomputable section
open MSSC.Edition2.Dense CyclicBank

variable {D : Design} {c digit k : ℕ} {F : Fixed D c digit}
    {I : Type} {S : Scope I} {v : I → Batch F k}
    {X Y : I → Parcel.Feed} {high : I → ℕ}

def call (w : Batch F k) (addr high : ℕ) (X Y : Parcel.Feed) : F.Job :=
  w.task.job addr high X Y

namespace Input

theorem execute (h : Input S v)
    (code : Reads S (fun i => (v i).profile.code))
    (first : Parcel.Source S (fun i => (v i).profile.n) X)
    (second : Parcel.Source S (fun i => (v i).profile.n) Y)
    (addr : Reads S S.h) (wide : Reads S high) (cap : Poly S.n high)
    (reg : ∀ i, 80 ≤ S.h i) (init : ∀ i j, j < 80 → S.data i j = 0) :
    let job := fun i => (v i).call (S.h i) (high i) (X i) (Y i)
    let peak := fun i => Sparse.limit F.Z (job i)
    Reads S peak ∧
    ∃ out, Write (S.grow peak) out (fun i => time digit (2^F.base.phi) (job i)) ∧
      (∀ i j, j < S.h i ∨ last F.Z (job i) ≤ j → out i j = S.data i j) ∧
      Sparse.Probes ((S.grow peak).update out) F.Z job := by
  have eq : (fun i => (v i).profile.n) = (fun i => (v i).task.v.n) :=
    funext fun i => (v i).length.symm
  rw [eq] at first second
  exact Parcel.Input.execute (p:=F.base.sheet) F.Z F.binary.1 (h.parcel code)
    first second addr wide cap reg init

end Input
end
end MSSC.Edition2.Profile.Fixed.Batch
