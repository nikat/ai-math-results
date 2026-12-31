import MSSC.PackPair

/-! Reduction operations preserve the polynomial certificate interface. -/
namespace MSSC.Pack
variable {X Y Z A B C I J K U V W : Type} {m n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}
  {P : I → J → K → Int} {Q : U → V → W → Int}

def Step.both (D : Step S T) (E : Step P Q) :
    Step (pair S P) (pair T Q) where
  deg := D.deg+E.deg
  level := D.level+E.level
  a := fun i q f => D.a i.1 q (fun x => E.a i.2 q (fun u => f (x,u)))
  b := fun i q f => D.b i.1 q (fun y => E.b i.2 q (fun v => f (y,v)))
  c := fun i q f => D.c i.1 q (fun z => E.c i.2 q (fun w => f (z,w)))
  ha := fun i => (D.ha i.1).pair (E.ha i.2)
  hb := fun i => (D.hb i.1).pair (E.hb i.2)
  hc := fun i => (D.hc i.1).pair (E.hc i.2)
  matchT := by
    intro i j k
    simp only [pair,(D.ha _).mul_right,(E.ha _).mul_left,
      (D.hb _).mul_right,(E.hb _).mul_left,(D.hc _).mul_right,(E.hc _).mul_left]
    exact (D.matchT _ _ _).mul (E.matchT _ _ _)

def Shared.both {L : X → B → C → Int} {M : I → V → W → Int}
    (D : Shared S L) (E : Shared P M) :
    Shared (pair S P) (pair L M) :=
  let F := D.step.both E.step
  ⟨F.deg,F.level,F.b,F.c,F.hb,F.hc,F.matchT⟩

def Step.select (D : Step S T) (E : Select T P) : Step S P where
  deg := D.deg
  level := D.level
  a := D.a ∘ E.a
  b := D.b ∘ E.b
  c := D.c ∘ E.c
  ha := fun _ => D.ha _
  hb := fun _ => D.hb _
  hc := fun _ => D.hc _
  matchT := by
    intro i j k
    rw [← E.eq]
    exact D.matchT _ _ _

def Step.source (D : Step S T) (E : Select P S) : Step P T where
  deg := D.deg
  level := D.level
  a := fun i q f => D.a i q (f ∘ E.a)
  b := fun i q f => D.b i q (f ∘ E.b)
  c := fun i q f => D.c i q (f ∘ E.c)
  ha := fun i => (D.ha i).compose (e:=0) (fun x _ f => f (E.a x)) (fun _ => Linear.probe _)
  hb := fun i => (D.hb i).compose (e:=0) (fun y _ f => f (E.b y)) (fun _ => Linear.probe _)
  hc := fun i => (D.hc i).compose (e:=0) (fun z _ f => f (E.c z)) (fun _ => Linear.probe _)
  matchT := by
    intro i j k
    simp only [Function.comp_def,E.eq]
    exact D.matchT _ _ _

def Step.copiesOf (D : Step S T) (w : Nat) : Step (copies w S) (copies w T) where
  deg := D.deg
  level := D.level
  a := fun i q f => D.a i.2 q (fun x => f (i.1,x))
  b := fun j q f => D.b j.2 q (fun y => f (j.1,y))
  c := fun k q f => D.c k.2 q (fun z => f (k.1,z))
  ha := fun i => (D.ha i.2).compose (e:=0) (fun x _ f => f (i.1,x)) (fun _ => Linear.probe _)
  hb := fun j => (D.hb j.2).compose (e:=0) (fun y _ f => f (j.1,y)) (fun _ => Linear.probe _)
  hc := fun k => (D.hc k.2).compose (e:=0) (fun z _ f => f (k.1,z)) (fun _ => Linear.probe _)
  matchT := by
    intro i j k
    by_cases p : i.1=j.1 ∧ j.1=k.1
    · simp only [copies,ite_eq_left p]; exact D.matchT _ _ _
    · intro q _
      exact ⟨0,by simp [copies,p,(D.ha _).null,(D.hb _).null,(D.hc _).null]⟩

def flip (S : X → Y → Z → Int) := fun x z y => S x y z

def Step.flipYZ (D : Step S T) : Step (flip S) (flip T) where
  deg := D.deg
  level := D.level
  a := D.a
  b := D.c
  c := D.b
  ha := D.ha
  hb := D.hc
  hc := D.hb
  matchT := by
    intro i k j q hq
    have e := fun x => (D.hb j).swap (D.hc k) q (S x)
    obtain ⟨u,hu⟩ := D.matchT i j k q hq
    dsimp only at hu
    simp only [e] at hu
    exact ⟨u,hu⟩

def Shared.flipYZ {L : X → B → C → Int} (D : Shared S L) :
    Shared (flip S) (flip L) :=
  ⟨D.deg,D.level,D.c,D.b,D.hc,D.hb,D.step.flipYZ.matchT⟩

def rotate (S : X → Y → Z → Int) := fun y z x => S x y z

def Step.rotate (D : Step S T) : Step (Pack.rotate S) (Pack.rotate T) where
  deg := D.deg
  level := D.level
  a := D.b
  b := D.c
  c := D.a
  ha := D.hb
  hb := D.hc
  hc := D.ha
  matchT := by
    intro j k i q hq
    obtain ⟨u,hu⟩ := D.matchT i j k q hq
    dsimp only at hu
    rw [(D.ha i).swap (D.hb j) q (fun x y => D.c k q (S x y))] at hu
    have e := fun y => (D.ha i).swap (D.hc k) q (fun x z => S x y z)
    simp only [e] at hu
    exact ⟨u,hu⟩

end MSSC.Pack
