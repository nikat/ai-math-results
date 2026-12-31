import MSSC.MosaicWire
import MSSC.MosaicLeft

/-! The stored grids are shared across all splits, including their
row numbers and local address codes. Only the output letter uses
the chosen split. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {n m t u v b c s r d w : Nat}

variable {K L β k q H W V i a x y z : Nat} {f g h : Table n} {ρ : Roles} {st : Mem}

def Code.resize (C : Code n t m u v b w d) {t' : Nat} (eq : t = t') :
    Code n t' m u v b w d := eq ▸ C

theorem Code.resize_same (C : Code n t m u v b w d) {t' : Nat} (eq : t = t') :
    (C.resize eq).loc = C.loc ∧ (C.resize eq).rawX = C.rawX ∧ (C.resize eq).rawB = C.rawB := by
  cases eq
  exact ⟨rfl,rfl,rfl⟩

variable (C : Code n t m u v b w d) (T : LocalTensor (u*v) b c s r)
    (slot : Fin m → Fin s → Fin n) (A B : Nat)

def Query (p : Part n) (i : Nat) (l : Join.Label n) (z : Word c m) :=
  ∃ eq : t = (p.stage i).D.bits,
    let U := C.resize eq
    ∃ γ J pool tag guard tail,
      Geometry p i U slot ∧ Rows p i U T J pool tag guard ∧
      Output p i U T slot l γ z J pool tag A B ∧ Alphabet p i U T slot z ∧
      Layers p i U T slot l z guard A B tail

variable (parts : List (Part n)) (labels : Part n → List (Join.Label n))
    (z : Part n → Join.Label n → Word c m) (i : Nat)

theorem projection (β k : Nat) (f g h : Table n) (ρ : Roles)
    (roles : ∀ p ∈ parts, p.plan.r = ρ)
    (sub : ∀ p ∈ parts, labels p ⊆ p.keys)
    (ok : ∀ p ∈ parts, ∀ l ∈ labels p, Query C T slot A B p i l (z p l))
    (eq : d = m/K+1) :
    let U : Code n t m u v b w (m/K+1) := eq ▸ C
    BankK.Projection (K:=K) (U.rawX (AxisK.X β k f g h ρ)) (U.rawB (AxisK.Y β k f g h ρ))
      parts id β k f g h i labels z (fun _ l => pack U.loc l.1) T.tensor A B := by
  subst d
  refine ⟨sub,?_⟩
  intro p hp l hl
  obtain ⟨he,γ,J,pool,tag,guard,tail,geo,rows,out,alpha,layers⟩ := ok p hp l hl
  let U := C.resize he
  obtain ⟨loc,x,y⟩ := C.resize_same he
  refine ⟨?_,U.inputs (p.stage i).D,γ,?_,?_,?_⟩
  · rw [←loc]
    exact out.size
  · apply List.Perm.of_eq
    rw [←roles p hp]
    exact (congrFun x.symm _).trans (Code.rawX_eq _ U _)
  · apply List.Perm.of_eq
    rw [←roles p hp]
    exact (congrFun y.symm _).trans (Code.rawB_eq _ U _)
  · rw [←loc]
    exact realizes p i U T slot l γ (z p l) J pool tag guard A B tail geo rows out alpha layers

end MSSC.RAM.Flow.MosaicK
