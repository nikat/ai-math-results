import MSSC.PackPivot

/-! Carry three dot products and a batch of independent copies through
a pivot. All reindexings are explicit probes with integral coefficients. -/
namespace MSSC.Pack
open Kron
variable {X Y Z A B C I J K : Type} {q r s t m n h : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int} {P : I → J → K → Int}

abbrev leg (q s t : Nat) (X : Type) := Fin q × Fin s × Fin t × X

def frame (q r s t : Nat) (S : X → Y → Z → Int)
    (x : leg q s t X) (y : leg q t r Y) (z : leg q r s Z) :=
  if x.1 = y.1 ∧ y.1 = z.1 ∧ x.2.2.1 = y.2.1 ∧ y.2.2.1 = z.2.1 ∧ z.2.2.1 = x.2.1 then
    S x.2.2.2 y.2.2.2 z.2.2.2
  else 0

theorem split_index {i j : Fin (m*n)} :
    i=j ↔ leftFin i = leftFin j ∧ rightFin i = rightFin j :=
  ⟨fun e => by simp [e],fun e =>
    (pairFin_eta i).symm.trans ((pairFin_inj.mpr e).trans (pairFin_eta j))⟩

def frameSplit (S : X → Y → Z → Int) (P : I → J → K → Int) (q r s t m n : Nat) :
    Select (frame (m*q) (n*r) s t (pair S P))
      (pair (copies m (batch n S)) (frame q r s t P)) where
  a := fun x => (pairFin x.1.1 x.2.1,x.2.2.1,x.2.2.2.1,x.1.2,x.2.2.2.2)
  b := fun y => (pairFin y.1.1 y.2.1,y.2.2.1,pairFin y.1.2.1 y.2.2.2.1,y.1.2.2,y.2.2.2.2)
  c := fun z => (pairFin z.1.1 z.2.1,pairFin z.1.2.1 z.2.2.1,z.2.2.2.1,z.1.2.2,z.2.2.2.2)
  eq := by
    intro x y z
    simp only [frame,pair,copies,batch,pairFin_inj]
    grind

def frameJoin (S : X → Y → Z → Int) (P : I → J → K → Int) (q r s t m n : Nat) :
    Select (pair (copies m (batch n S)) (frame q r s t P))
      (frame (m*q) (n*r) s t (pair S P)) where
  a := fun x => ((leftFin x.1,x.2.2.2.1),rightFin x.1,x.2.1,x.2.2.1,x.2.2.2.2)
  b := fun y => ((leftFin y.1,leftFin y.2.2.1,y.2.2.2.1),
    rightFin y.1,y.2.1,rightFin y.2.2.1,y.2.2.2.2)
  c := fun z => ((leftFin z.1,leftFin z.2.1,z.2.2.2.1),
    rightFin z.1,rightFin z.2.1,z.2.2.1,z.2.2.2.2)
  eq := by
    intro x y z
    have a := split_index (i:=x.1) (j:=y.1)
    have b := split_index (i:=y.1) (j:=z.1)
    have c := split_index (i:=y.2.2.1) (j:=z.2.1)
    simp only [frame,pair,copies,batch]
    grind

def frameSame (D : Select S T) (q r s t : Nat) :
    Select (frame q r s t S) (frame q r s t T) where
  a := fun x => (x.1,x.2.1,x.2.2.1,D.a x.2.2.2)
  b := fun y => (y.1,y.2.1,y.2.2.1,D.b y.2.2.2)
  c := fun z => (z.1,z.2.1,z.2.2.1,D.c z.2.2.2)
  eq := by simp [frame,D.eq]

def frameTurn (S : X → Y → Z → Int) (q r s t : Nat) :
    Select (rotate (frame q r s t S)) (frame q s t r (rotate S)) :=
  ⟨id,id,id,by intro x y z; simp only [rotate,frame,id_eq]; grind⟩

def frameBack (S : X → Y → Z → Int) (q r s t : Nat) :
    Select (frame q s t r (rotate S)) (rotate (frame q r s t S)) :=
  ⟨id,id,id,by intro x y z; simp only [rotate,frame,id_eq]; grind⟩

def frameShrink {r' s' t' : Nat} (S : X → Y → Z → Int)
    (hr : r' ≤ r) (hs : s' ≤ s) (ht : t' ≤ t) (q : Nat) :
    Select (frame q r s t S) (frame q r' s' t' S) where
  a := fun x => (x.1,x.2.1.castLE hs,x.2.2.1.castLE ht,x.2.2.2)
  b := fun y => (y.1,y.2.1.castLE ht,y.2.2.1.castLE hr,y.2.2.2)
  c := fun z => (z.1,z.2.1.castLE hr,z.2.2.1.castLE hs,z.2.2.2)
  eq := by
    intro x y z
    simp only [frame,← Fin.val_inj,Fin.val_castLE]

def frameStage (D : Step (copies (2*m) (batch n S)) (copies m (batch m T)))
    (P : I → J → K → Int) (r s t : Nat) (h : m ∣ q) :
    Step (frame (2*q) (n*r) s t (pair S P)) (frame q (m*r) s t (pair T P)) := by
  let p := q/m
  have e : m*p=q := Nat.mul_div_cancel' h
  have z := ((D.both (Select.refl (frame p r s t P)).step).source
    (frameSplit S P p r s t (2*m) n)).select (frameJoin T P p r s t m m)
  rw [Nat.mul_assoc 2 m p,e] at z
  exact z

end MSSC.Pack
