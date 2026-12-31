import MSSC.PackFrame

/-! Three orientations, each taking its short arguments in cyclic order. -/
namespace MSSC.Pack
open Exchange
variable {X Y Z A B C : Type} {i j k a b c d e f n m p u v h q r s t : Nat}

def Select.powers {S : X → Y → Z → Int} {T : A → B → C → Int}
    (D : Select S T) (n : Nat) : Select (power S n) (power T n) :=
  ⟨fun x j => D.a (x j),fun y j => D.b (y j),fun z j => D.c (z j),by simp [power,D.eq]⟩

def cycle3 (X Y Z : Type) (x : (Z × X) × Y) := ((x.1.2,x.2),x.1.1)
def cycle2 (X Y Z : Type) (x : (X × Y) × Z) := ((x.2,x.1.1),x.1.2)

def wheel (i j k b c d e f a : Nat) :=
  pair (pair (power (mulForm f a) k) (power (rotate (mulForm d e)) j))
    (power (rotate (rotate (mulForm b c))) i)

def wheelTurn (i j k b c d e f a : Nat) :
    Select (rotate (wheel i j k b c d e f a)) (wheel j k i d e f a b c) :=
  ⟨cycle3 _ _ _,cycle3 _ _ _,cycle3 _ _ _,by
    intro x y z
    simp only [rotate,wheel,cycle3,pair,power]
    ac_rfl⟩

def wheelBack (i j k b c d e f a : Nat) :
    Select (wheel j k i d e f a b c) (rotate (wheel i j k b c d e f a)) :=
  ⟨cycle2 _ _ _,cycle2 _ _ _,cycle2 _ _ _,by
    intro x y z
    simp only [rotate,wheel,cycle2,pair,power]
    ac_rfl⟩

def longSwap (d e : Nat) : Select (rotate (mulForm d e)) (flip (mulForm e d)) :=
  ⟨id,Fin.cast (Nat.add_comm _ _),id,by intro x y z; simp [rotate,flip,mulForm,Nat.add_comm]⟩

def longBack (d e : Nat) : Select (flip (mulForm e d)) (rotate (mulForm d e)) :=
  ⟨id,Fin.cast (Nat.add_comm _ _),id,by intro x y z; simp [rotate,flip,mulForm,Nat.add_comm]⟩

def wheelStage (f0 : e+a+d ≤ n*u) (g0 : e+d+a ≤ m*v) (pu : 0 < u) (pv : 0 < v)
    (hk : h ≤ k) (hj : h ≤ j) (b c i r s t : Nat) (div : width n m k j h ∣ q) :
    Step (frame (2*q) (cost n m k j*r) s t (wheel i j k b c (d+v) e e (a+u)))
      (frame q (width n m k j h*r) s t (wheel i j k b c d e e a)) := by
  let W := power (rotate (rotate (mulForm b c))) i
  let D := frameStage (pivot f0 g0 pu pv hk hj) W r s t div
  let L := ((Select.refl (power (mulForm e (a+u)) k)).both
    ((longSwap (d+v) e).powers j)).both (Select.refl W)
  let R := ((Select.refl (power (mulForm e a) k)).both
    ((longBack d e).powers j)).both (Select.refl W)
  exact (D.source (frameSame L _ _ _ _)).select (frameSame R _ _ _ _)

def wheelReverse {a' b' c' d' e' f' q' r' s' t' : Nat}
    (D : Step (frame q s t r (wheel j k i d e f a b c))
      (frame q' s' t' r' (wheel j k i d' e' f' a' b' c'))) :
    Step (frame q r s t (wheel i j k b c d e f a))
      (frame q' r' s' t' (wheel i j k b' c' d' e' f' a')) :=
  ((D.source ((frameTurn _ _ _ _ _).thenSel
    (frameSame (wheelTurn ..) _ _ _ _))).select
    ((frameSame (wheelBack ..) _ _ _ _).thenSel (frameBack _ _ _ _ _))).rotate.rotate

end MSSC.Pack
