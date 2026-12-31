import MSSC.PackModes
import MSSC.PackTrans
import MSSC.KronIndex

/-! A complete pivot reduces independent products of the two
orientations to twice as many copies at the next pair of widths. -/
namespace MSSC.Pack
open Kron
open scoped Classical
variable {X Y Z A B C : Type} {m n h : Nat}

theorem product_if (n : Nat) (x y : Fin n → X) [DecidableEq X] (f : Fin n → Int) :
    Tensor.product n (fun j => if x j = y j then f j else 0) =
      if x=y then Tensor.product n f else 0 := by
  induction n with
  | zero =>
    have e : x=y := by funext i; exact i.elim0
    simp [e]
  | succ n ih =>
    have b : x=y ↔ (fun i : Fin n => x i.castSucc) = (fun i => y i.castSucc) ∧
        x (Fin.last n) = y (Fin.last n) := by
      constructor
      · intro e; simp [e]
      · intro e; funext i
        cases i using Fin.lastCases with
        | last => exact e.2
        | cast j => exact congrFun e.1 j
    rw [Tensor.product,Tensor.product,ih (fun i => x i.castSucc) (fun i => y i.castSucc)]
    grind

def Select.batchWords (S : X → Y → Z → Int) (c n : Nat) :
    Select (batch (c^n) (power S n)) (power (batch c S) n) where
  a := id
  b := fun y => (index (fun i => (y i).1),fun i => (y i).2)
  c := fun z => (index (fun i => (z i).1),fun i => (z i).2)
  eq := by
    intro x y z
    have b : ∀ u v : Word c n, index u = index v ↔ u=v := by
      intro u v
      exact ⟨fun e => (unindex_index u).symm.trans
        ((congrArg unindex e).trans (unindex_index v)),congrArg index⟩
    simp only [batch,power,id_eq,b]
    exact (product_if n (fun i => (y i).1) (fun i => (z i).1)
      (fun i => S (x i) (y i).2 (z i).2)).symm

def Select.batchPair (S : X → Y → Z → Int) (T : A → B → C → Int) (p q : Nat) :
    Select (batch (p*q) (pair S T)) (pair (batch p S) (batch q T)) where
  a := id
  b := fun y => (pairFin y.1.1 y.2.1,y.1.2,y.2.2)
  c := fun z => (pairFin z.1.1 z.2.1,z.1.2,z.2.2)
  eq := by
    intro x y z
    simp only [batch,pair,id_eq,pairFin_inj]
    grind

def Select.reorder (S : X → Y → Z → Int) (T : A → B → C → Int)
    (hn : h ≤ n) (hm : h ≤ m) :
    Select (pair (pair (power S (n-h)) (power T h)) (pair (power T (m-h)) (power S h)))
      (pair (power S n) (power T m)) := by
  have E := (((Select.refl (pair (power S (n-h)) (power T h))).both
    (Select.switch (power T (m-h)) (power S h))).thenSel (Select.cross ..)).thenSel
    ((Select.concat ..).both (Select.concat ..))
  rw [Nat.sub_add_cancel hn,Nat.add_sub_of_le hm] at E
  exact E

namespace Exchange
variable {a b c d e t u : Nat}

def duo (a b d n m : Nat) :=
  pair (power (mulForm a b) n) (power (flip (mulForm a d)) m)

def width (c e n m h : Nat) := count c n h * count e m h
def cost (c e n m : Nat) := c^n*e^m

def flipped (a b c t : Nat) : Select (batch c (flip (mulForm a (b+t)))) (flip (source a b c t)) :=
  ⟨id,id,id,by intro x z y; simp [source,batch,flip,eq_comm]⟩

def pivot (f : a+b+d ≤ c*t) (g : a+d+b ≤ e*u) (pt : 0 < t) (pu : 0 < u)
    (hn : h ≤ n) (hm : h ≤ m) :
    Step (copies (2*width c e n m h) (batch (cost c e n m) (duo a (b+t) (d+u) n m)))
      (copies (width c e n m h) (batch (width c e n m h) (duo a b d n m))) :=
  let L := (exchange f pt).step.powers n
  let R := ((exchange g pu).step.flipYZ.source (flipped a d e u)).powers m
  let W := ((words a b c d n h hn).both (words a d e b m h hm).flipYZ).select
    (Select.reorder (mulForm a b) (flip (mulForm a d)) hn hm)
  let P := (Select.batchPair (power (mulForm a (b+t)) n)
    (power (flip (mulForm a (d+u))) m) (c^n) (e^m)).thenSel
      ((Select.batchWords _ c n).both (Select.batchWords _ e m))
  (((L.both R).source P).copiesOf _).trans W.independent

end Exchange
end MSSC.Pack
