import MSSC.PackRectangle
import MSSC.LetterEngine
import MSSC.KronIndex

/-! Specialize rectangular multiplication to the project's mixed engine.
The second input is an arbitrary integral linear map. This accounts for
all mask tests and for repeated entries across different splits. -/
namespace MSSC.RAM.Flow.LetterK.Spec
open MSSC.Pack Covering Kron MosaicK

variable {s r k J : Nat} (L : Spec s r)

def packRow (x : Fin (L.R*2^L.t*L.xs.length)) := leftFin (leftFin x)
def packInner (x : Fin (L.R*2^L.t*L.xs.length)) := pairFin (rightFin (leftFin x)) (rightFin x)

def packFirst (i : Fin (2^L.t*L.xs.length)) :=
  pairFin (pairFin (⟨0,L.rows⟩ : Fin L.R) (leftFin i)) (rightFin i)

def packLast (i : Fin L.zs.length) := pairFin (⟨0,L.rows⟩ : Fin L.R) i

theorem packRow_test (x : Fin (L.R*2^L.t*L.xs.length)) (y : Fin L.ys.length)
    (z : Fin (L.R*L.zs.length)) :
    L.T.Fits x y z ↔ L.packRow x = leftFin z ∧ L.T.Fits (L.packFirst (L.packInner x)) y (L.packLast (rightFin z)) := by
  simp only [T,DonorK.LocalTensor.Fits,left,out,packRow,packInner,packFirst,packLast,
    leftFin_pairFin,rightFin_pairFin,Fin.val_inj,true_and]

def packRowsIn (x : Word (L.R*2^L.t*L.xs.length) k) :=
  (index (fun j => L.packRow (x j)),index (fun j => L.packInner (x j)))

def packRowsOut (z : Word (L.R*L.zs.length) k) :=
  (index (fun j => leftFin (z j)),index (fun j => rightFin (z j)))

def packRightEntry (y : Word L.ys.length k)
    (a : Fin ((2^L.t*L.xs.length)^k) × Fin (L.zs.length^k)) :=
  power L.T.tensor k (fun j => L.packFirst (unindex a.1 j)) y (fun j => L.packLast (unindex a.2 j))

theorem packRow_test_power (x : Word (L.R*2^L.t*L.xs.length) k)
    (y : Word L.ys.length k) (z : Word (L.R*L.zs.length) k) :
    power L.T.tensor k x y z =
      if (L.packRowsIn x).1 = (L.packRowsOut z).1 then
        L.packRightEntry y ((L.packRowsIn x).2,(L.packRowsOut z).2) else 0 := by
  have key : (L.packRowsIn x).1 = (L.packRowsOut z).1 ↔ ∀ j, L.packRow (x j) = leftFin (z j) := by
    unfold packRowsIn packRowsOut
    constructor
    · intro h
      have e := congrArg (@unindex L.R k) h
      simp only [unindex_index] at e
      exact congrFun e
    · exact fun h => congrArg index (funext h)
  simp only [packRightEntry,packRowsIn,packRowsOut,unindex_index,power,DonorK.LocalTensor.product_eq] at *
  have tests : (∀ j, L.T.Fits (x j) (y j) (z j)) ↔
      (∀ j, L.packRow (x j) = leftFin (z j)) ∧
      (∀ j, L.T.Fits (L.packFirst (L.packInner (x j))) (y j) (L.packLast (rightFin (z j)))) :=
    ⟨fun h => ⟨fun j => ((L.packRow_test ..).mp (h j)).1,fun j => ((L.packRow_test ..).mp (h j)).2⟩,
      fun h j => (L.packRow_test ..).mpr ⟨h.1 j,h.2 j⟩⟩
  split
  · rename_i h
    obtain ⟨u,v⟩ := tests.mp h
    rw [ite_eq_left (key.mpr u),ite_eq_left v]
  · rename_i h
    split
    · rename_i e
      rw [ite_eq_right (fun v => h (tests.mpr ⟨key.mp e,v⟩))]
    · rfl

theorem rectangular_fits (hk : 0 < k)
    (F : Formula (rectangle (L.R^k) (L.zs.length^k) ((2^L.t*L.xs.length)^k)))
    (small : F.rows.length < J^k) : Kron.Fits L.T.tensor J := by
  obtain ⟨G,g⟩ := F.restrictMatrix (power L.T.tensor k) L.packRowsIn L.packRightEntry L.packRowsOut L.packRow_test_power
  exact G.block hk (g ▸ small)

end MSSC.RAM.Flow.LetterK.Spec
