import MSSC.PackProfileCall
import MSSC.PackQueryExec

/-! The same fixed plan performs every orientation of every batch
of every sorted profile of the design. -/
namespace MSSC.Edition2.Profile.Fixed.Batch.Input
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit k : ℕ} {F : Fixed D c digit}
    {I : Type} {S : Scope I} {v : I → Batch F k} {a : I → Back}
    {X Y : I → Parcel.Feed} {e dest H : I → ℕ}

theorem update (h : Input S v)
    (code : Reads S (fun i => (v i).profile.code))
    (first : Parcel.Source S (fun i => (v i).profile.n) X)
    (second : Parcel.Source S (fun i => (v i).profile.n) Y)
    (back : Back.Input S (fun i => (v i).profile.n) (fun i => (v i).task.v.cellCount) a)
    (width : Reads S e) (cap : Poly S.n e)
    (o : Output) (l : Leg)
    (area : Contraction.Array S dest (fun i => Back.size o (v i).task.v l) H)
    (room : ∀ i, (v i).task.temporary (a i) o (X i) (Y i) (e i) digit
      (2^F.base.phi) F.K (S.h i) ≤ dest i) :
    ∃ out, Write (S.grow H) out (fun i => (v i).task.invoice (a i) o
      (X i) (Y i) (e i) digit (2^F.base.phi)) ∧
      Effect S dest (fun i => Back.size o (v i).task.v l)
        (fun i => ((a i).queries o (v i).task).result (X i) (Y i) (e i) l) out := by
  have eq : (fun i => (v i).profile.n) = (fun i => (v i).task.v.n) :=
    funext fun i => (v i).length.symm
  rw [eq] at first second back
  exact Parcel.Input.update (p:=F.base.sheet) (Z:=F.Z) (h.parcel code) first second back
    width cap F.base.format F.binary.1 F.free_roles.1 o l area room

end
end MSSC.Edition2.Profile.Fixed.Batch.Input
