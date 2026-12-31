import MSSC.PackStepPair

namespace MSSC.Pack
variable {X Y Z A B C I J K : Type} {m n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}
  {P : I → J → K → Int}

def glue (f : Fin m → X) (g : Fin n → X) : Fin (m+n) → X :=
  Fin.addCases (motive:=fun _ => X) f g

@[simp] theorem glue_left (f : Fin m → X) (g : Fin n → X) (i : Fin m) :
    glue f g (i.castAdd n) = f i := by simp [glue]

@[simp] theorem glue_right (f : Fin m → X) (g : Fin n → X) (i : Fin n) :
    glue f g (i.natAdd m) = g i := by simp [glue]

def Family.merge (D : Family m S T) (E : Family n S T)
    (p : ∀ i j x y z, S x (D.b i y) (E.c j z) = 0)
    (q : ∀ i j x y z, S x (E.b j y) (D.c i z) = 0) : Family (m+n) S T where
  a := glue D.a E.a
  b := glue D.b E.b
  c := glue D.c E.c
  diagonal := by
    intro i
    cases i using Fin.addCases <;> simp [D.diagonal,E.diagonal]
  off := by
    intro i j h x y z
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j => simp [D.off i j (fun e => h (congrArg (Fin.castAdd n) e))]
      | right j => simp [p]
    | right i =>
      cases j using Fin.addCases with
      | left j => simp [q]
      | right j => simp [E.off i j (fun e => h (congrArg (Fin.natAdd m) e))]

def Select.concat (S : X → Y → Z → Int) (m n : Nat) :
    Select (pair (power S m) (power S n)) (power S (m+n)) :=
  ⟨fun x => (Tensor.headWord n x,Tensor.tailWord m x),
    fun y => (Tensor.headWord n y,Tensor.tailWord m y),
    fun z => (Tensor.headWord n z,Tensor.tailWord m z),
    fun x y z => (Tensor.product_add m n (fun i => S (x i) (y i) (z i))).symm⟩

def Select.split (S : X → Y → Z → Int) (m n : Nat) :
    Select (power S (m+n)) (pair (power S m) (power S n)) :=
  ⟨fun x => glue x.1 x.2,fun y => glue y.1 y.2,fun z => glue z.1 z.2,by
    intro x y z
    simp only [pair,power,Tensor.product_add m n,glue_left,glue_right]⟩

def Select.single (S : X → Y → Z → Int) : Select (power S 1) S :=
  ⟨fun x _ => x,fun y _ => y,fun z _ => z,by intros; simp [power,Tensor.product]⟩

def Select.fromSingle (S : X → Y → Z → Int) : Select S (power S 1) :=
  ⟨fun x => x (Fin.last 0),fun y => y (Fin.last 0),fun z => z (Fin.last 0),by
    intros; simp [power,Tensor.product]⟩

def Select.extend (S : X → Y → Z → Int) (n : Nat) :
    Select (pair (power S n) S) (power S (n+1)) :=
  ((Select.refl _).both (Select.fromSingle S)).thenSel (Select.concat S n 1)

def Select.pop (S : X → Y → Z → Int) (n : Nat) :
    Select (power S (n+1)) (pair (power S n) S) :=
  (Select.split S n 1).thenSel ((Select.refl _).both (Select.single S))

def Step.powers (D : Step S T) : (n : Nat) → Step (power S n) (power T n)
  | 0 => (⟨fun _ => Fin.elim0,fun _ => Fin.elim0,fun _ => Fin.elim0,fun _ _ _ => rfl⟩ :
       Select (power S 0) (power T 0)).step
  | n+1 => (((D.powers n).both D).source (Select.pop S n)).select (Select.extend T n)

def Family.flipYZ (D : Family m S T) : Family m (flip S) (flip T) where
  a := D.a
  b := D.c
  c := D.b
  diagonal := fun _ _ _ _ => D.diagonal ..
  off := fun _ _ h _ _ _ => D.off _ _ (Ne.symm h) ..

end MSSC.Pack
