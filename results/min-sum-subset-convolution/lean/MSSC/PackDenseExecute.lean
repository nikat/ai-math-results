import MSSC.PackDenseCapacity

/-! Compose record generation and the exact normalized kernel,
including its readable high-water mark. -/
namespace MSSC.Edition2.Dense.Parcel.Input
open Block CyclicBank Sparse
variable {m d r : Nat} {p : Sheet m d r} {c K J digit : Nat}
    {I : Type} {S : Scope I} {w : I → Parcel p} {X Y : I → Feed} {high : I → Nat}

theorem execute (Z : CyclicBank.Plan p.A p.B c K J digit) (bin : Sparse.Binary Z)
    (h : Input S w) (first : Source S (fun i => (w i).v.n) X)
    (second : Source S (fun i => (w i).v.n) Y)
    (addr : Reads S S.h) (wide : Reads S high) (cap : Poly S.n high)
    (reg : ∀ i, 80 ≤ S.h i) (init : ∀ i j, j < 80 → S.data i j = 0) :
    let call := fun i => (w i).job (S.h i) (high i) (X i) (Y i)
    let peak := fun i => Sparse.limit Z (call i)
    Reads S peak ∧
    ∃ out, Write (S.grow peak) out (fun i => time digit J (call i)) ∧
      (∀ i j, j < S.h i ∨ last Z (call i) ≤ j → out i j = S.data i j) ∧
      Probes ((S.grow peak).update out) Z call :=
  let ready := h.supply first second addr wide cap
  let bound := ready.limit Z
  ⟨bound,ready.execute bin (fun i => room Z (w i) (reg i) _ _ _) init bound.log_poly⟩

end MSSC.Edition2.Dense.Parcel.Input
