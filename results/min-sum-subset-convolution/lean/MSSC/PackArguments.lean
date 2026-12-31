import MSSC.PackConsume

/-! A finite list of assignments with parallel semantics. Right hand
sides read the initial heap, including when destinations overlap it. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I}

abbrev Args (I : Type) := List (Nat × (I → Int))

def install (m : Mem) (x : I) : Args I → Mem
  | [] => m
  | (j,v)::r => write (install m x r) j (v x)

theorem install_frame (m : Mem) (x : I) (a : Args I) {j : Nat}
    (away : ∀ p ∈ a, p.1 ≠ j) : install m x a j = m j := by
  induction a with
  | nil => rfl
  | cons p r ih =>
    rw [install,write_other (Ne.symm (away p (by simp)))]
    exact ih fun q h => away q (by simp [h])

theorem Write.install (a : Args I)
    (ready : ∀ p ∈ a, Read S p.2 ∧ ∀ x, p.1 < S.h x) :
    Write S (fun x => Edition2.install (S.data x) x a) (fun _ => 0) := by
  induction a generalizing S with
  | nil => exact Write.skip S
  | cons p r ih =>
    obtain ⟨j,v⟩ := p
    obtain ⟨rd,lt⟩ := ready (j,v) (by simp)
    have next := ih (S:=S.bind v) (fun p hp =>
      let e := ready p (by simp [hp])
      ⟨e.1.bind v,e.2⟩)
    let d := fun x => Edition2.install (S.data x) x r
    have val : Read ((S.bind v).update d) v :=
      Read.argument (S:=(S.bind v).update d) none rd.short
    have after := (Reads.const ((S.bind v).update d) j).store lt val
    exact rd.scan.continueWith (next.comp after)

end MSSC.Edition2
