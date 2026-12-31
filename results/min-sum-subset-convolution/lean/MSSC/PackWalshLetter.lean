import MSSC.PackWalshCols

/-! The actual mixed tensor divided into a structural compatibility
test and a translation on the coordinates outside the second set. -/
namespace MSSC.Pack.Walsh
open Covering Mask RAM.Flow RAM.Flow.LetterK Kron
variable {s r : Nat} (L : Spec s r)

abbrev First := Fin (L.R*2^L.t*L.xs.length)
abbrev Second := Fin L.ys.length
abbrev Test := Fin (L.R*L.zs.length)

def pivotOf (z : Test L) := L.zs[rightFin z]

theorem pivot_mem (z : Test L) : pivotOf L z ∈ L.zs := List.getElem_mem ..

def addr (x : First L) := decode L.t (rightFin (leftFin x))
def maskOn (c : Col s r) (μ : Addr L.t) (j : Fin s) := L.action μ c.1 j
def fstBits (i : Fin L.xs.length) := bitsOf L.xs[i]
def sndBits (j : Second L) := bitsOf L.ys[j]

def compatible (c : Col s r) (i : Fin L.xs.length) (j : Second L) : Prop :=
  let X := fstBits L i
  let Y := sndBits L j
  let field := L.field c.1
  let J := bitsOf c.2.1
  (List.finRange s).countP (fun k => field k && X k) = L.need ∧
  (∀ k, field k = true → Y k = J k) ∧
  (∀ k, field k = true → J k = true → X k = false) ∧
  (∀ k, field k = false → (X k && Y k) = false ∧ (X k || Y k) = true)

instance (c : Col s r) (i : Fin L.xs.length) (j : Second L) :
    Decidable (compatible L c i j) := by unfold compatible; infer_instance

def shiftOK (p : Col s r) (x : First L) : Prop :=
  ∀ j, active L p j = true → fstBits L (rightFin x) j =
    addBit (maskOn L p (addr L x) j) (bitsOf p.2.2 j)

instance (p : Col s r) (x : First L) : Decidable (shiftOK L p x) := by
  unfold shiftOK
  infer_instance

theorem row_event (x : First L) (y : Second L) (z : Test L) :
    L.T.Fits x y z ↔ L.packRow x = leftFin z ∧
      compatible L (pivotOf L z) (rightFin x) y ∧ shiftOK L (pivotOf L z) x := by
  have p := (active_mem L (pivotOf L z) (pivot_mem L z)).2
  let c := pivotOf L z
  have off : ∀ i, bitsOf c.2.1 i = true → bitsOf c.2.2 i = false := by
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro e
    have g := p i e
    change L.field c.1 i && !bitsOf c.2.1 i = true at g
    simp [hi] at g
  change L.T.Fits x y z ↔ L.packRow x = leftFin z ∧ compatible L c (rightFin x) y ∧ shiftOK L c x
  change (L.packRow x).val = (leftFin z).val ∧
    (List.finRange s).countP (fun k => L.field c.1 k && fstBits L (rightFin x) k) = L.need ∧
    (∀ j, L.field c.1 j = true → sndBits L y j = bitsOf c.2.1 j) ∧
    (∀ j, L.field c.1 j = true → fstBits L (rightFin x) j =
      shiftBit (bitsOf c.2.2 j) (bitsOf c.2.1 j) (maskOn L c (addr L x) j)) ∧
    (∀ j, L.field c.1 j = false →
      (fstBits L (rightFin x) j && sndBits L y j) = false ∧
      (fstBits L (rightFin x) j || sndBits L y j) = true) ↔ _
  rw [Fin.val_inj]
  simp only [compatible,shiftOK,active,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨row,a,b,h,d⟩
    refine ⟨row,⟨a,b,?_,d⟩,?_⟩
    · intro j f J
      simpa [shiftBit,J,off j J] using h j f
    · intro j f
      simpa [shiftBit,f.2] using h j f.1
  · rintro ⟨row,⟨a,b,k,d⟩,h⟩
    refine ⟨row,a,b,?_,d⟩
    intro j f
    cases p : bitsOf c.2.1 j with
    | false => simpa [shiftBit,p] using h j ⟨f,p⟩
    | true => simp [shiftBit,k j f p,off j p]

end MSSC.Pack.Walsh
