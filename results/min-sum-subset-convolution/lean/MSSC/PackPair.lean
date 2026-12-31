import MSSC.PackIndependent
import MSSC.FuseFactor

/-! Products of reductions and of families with a common first input. -/
namespace MSSC.Pack
open Kron
variable {X Y Z A B C I J K U V W : Type} {m n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}
  {P : I → J → K → Int} {Q : U → V → W → Int}

def pair (S : X → Y → Z → Int) (T : A → B → C → Int)
    (x : X × A) (y : Y × B) (z : Z × C) := S x.1 y.1 z.1 * T x.2 y.2 z.2

structure Select (S : X → Y → Z → Int) (T : A → B → C → Int) where
  a : A → X
  b : B → Y
  c : C → Z
  eq : ∀ i j k, S (a i) (b j) (c k) = T i j k

def Select.step (D : Select S T) : Step S T where
  deg := 0
  level := 0
  a := fun i _ f => f (D.a i)
  b := fun j _ f => f (D.b j)
  c := fun k _ f => f (D.c k)
  ha := fun _ => Linear.probe _
  hb := fun _ => Linear.probe _
  hc := fun _ => Linear.probe _
  matchT := by
    intro i j k q _
    exact ⟨0,by simp [D.eq]⟩

def Select.refl (S : X → Y → Z → Int) : Select S S := ⟨id,id,id,fun _ _ _ => rfl⟩

def Select.thenSel (D : Select S T) (E : Select T P) : Select S P :=
  ⟨D.a ∘ E.a,D.b ∘ E.b,D.c ∘ E.c,by simp [D.eq,E.eq]⟩

def Select.both (D : Select S T) (E : Select P Q) :
    Select (pair S P) (pair T Q) :=
  ⟨Prod.map D.a E.a,Prod.map D.b E.b,Prod.map D.c E.c,by simp [pair,D.eq,E.eq]⟩

def Select.switch (S : X → Y → Z → Int) (T : A → B → C → Int) :
    Select (pair S T) (pair T S) := ⟨Prod.swap,Prod.swap,Prod.swap,fun _ _ _ => Int.mul_comm ..⟩

def Select.assoc (S : X → Y → Z → Int) (T : A → B → C → Int) (P : I → J → K → Int) :
    Select (pair (pair S T) P) (pair S (pair T P)) :=
  ⟨fun x => ((x.1,x.2.1),x.2.2),fun y => ((y.1,y.2.1),y.2.2),
    fun z => ((z.1,z.2.1),z.2.2),fun _ _ _ => Int.mul_assoc ..⟩

def Select.unassoc (S : X → Y → Z → Int) (T : A → B → C → Int) (P : I → J → K → Int) :
    Select (pair S (pair T P)) (pair (pair S T) P) :=
  ⟨fun x => (x.1.1,x.1.2,x.2),fun y => (y.1.1,y.1.2,y.2),
    fun z => (z.1.1,z.1.2,z.2),fun _ _ _ => (Int.mul_assoc ..).symm⟩

def Select.cross (S : X → Y → Z → Int) (T : A → B → C → Int)
    (P : I → J → K → Int) (Q : U → V → W → Int) :
    Select (pair (pair S T) (pair P Q)) (pair (pair S P) (pair T Q)) :=
  ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun y => ((y.1.1,y.2.1),(y.1.2,y.2.2)),
    fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),by intros; unfold pair; dsimp only; ac_rfl⟩

def Family.select (D : Family n S T) (E : Select T P) : Family n S P where
  a := fun i => D.a i ∘ E.a
  b := fun i => D.b i ∘ E.b
  c := fun i => D.c i ∘ E.c
  diagonal := by simp [D.diagonal,E.eq]
  off := fun i j h x y z => D.off i j h x (E.b y) (E.c z)

def Family.source (D : Family n S T) (E : Select P S) (back : I → X)
    (h : ∀ x y z, P x (E.b y) (E.c z) = S (back x) y z) : Family n P T where
  a := fun i => E.a ∘ D.a i
  b := fun i => E.b ∘ D.b i
  c := fun i => E.c ∘ D.c i
  diagonal := by simp [E.eq,D.diagonal]
  off := by
    intro i j ne x y z
    exact (h ..).trans (D.off i j ne ..)

def Family.both (D : Family m S T) (E : Family n P Q) :
    Family (m*n) (pair S P) (pair T Q) where
  a := fun i => Prod.map (D.a (leftFin i)) (E.a (rightFin i))
  b := fun i => Prod.map (D.b (leftFin i)) (E.b (rightFin i))
  c := fun i => Prod.map (D.c (leftFin i)) (E.c (rightFin i))
  diagonal := by simp [pair,D.diagonal,E.diagonal]
  off := by
    intro i j ne x y z
    by_cases l : leftFin i = leftFin j
    · have r : rightFin i ≠ rightFin j := by
        intro r
        apply ne
        exact (pairFin_eta i).symm.trans ((pairFin_inj.mpr ⟨l,r⟩).trans (pairFin_eta j))
      simp [pair,E.off _ _ r]
    · simp [pair,D.off _ _ l]

def Family.one (S : X → Y → Z → Int) : Family 1 S S where
  a := fun _ => id
  b := fun _ => id
  c := fun _ => id
  diagonal := fun _ _ _ _ => rfl
  off := by intro i j h; exact False.elim (h (Subsingleton.elim ..))

def Family.empty (S : X → Y → Z → Int) (T : A → B → C → Int) : Family 0 S T where
  a := Fin.elim0
  b := Fin.elim0
  c := Fin.elim0
  diagonal := fun i => i.elim0
  off := fun i => i.elim0

end MSSC.Pack
