import MSSC.Powers

/-! Finite alphabets, words and the coefficient kernel of a Kronecker power. -/
namespace MSSC.Kron
open Tensor

abbrev Word (p n : Nat) := Fin n → Fin p
abbrev Matrix (p q : Nat) := Fin q → Fin p → Int

variable {p q r n : Nat}

def snoc (x : Word p n) (a : Fin p) : Word p (n+1) :=
  Fin.lastCases (motive:=fun _ => Fin p) a x

theorem snoc_last (x : Word p n) (a : Fin p) : snoc x a (Fin.last n) = a :=
  Fin.lastCases_last

theorem snoc_cast (x : Word p n) (a : Fin p) (i : Fin n) : snoc x a i.castSucc = x i :=
  Fin.lastCases_castSucc i

theorem snoc_eta (x : Word p (n+1)) :
    snoc (fun i => x i.castSucc) (x (Fin.last n)) = x := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [snoc_last]
  | cast => rw [snoc_cast]

def sigma (p : Nat) (f : Fin p → Int) := (List.ofFn f).sum

def sum (p : Nat) : (n : Nat) → (Word p n → Int) → Int
  | 0,f => f Fin.elim0
  | k+1,f => sigma p (fun a => sum p k (fun x => f (snoc x a)))

def entry (M : Matrix p q) (y : Word q n) (x : Word p n) : Int :=
  product n (fun i => M (y i) (x i))

def act (M : Matrix p q) (x : Word p n → Int) (y : Word q n) :=
  sum p n fun a => x a * entry M y a

def transpose (M : Matrix p q) : Matrix q p := fun j i => M i j

end MSSC.Kron
