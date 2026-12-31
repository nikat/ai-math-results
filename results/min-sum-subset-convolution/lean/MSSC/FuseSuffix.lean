import MSSC.CyclicPad
import MSSC.KronExact

/-! Integral rank-two decomposition of Boolean union, lifted to
blocks of any length including zero. -/
namespace MSSC.Kron

def unionBit : Tensor3 2 2 2 :=
  fun i j k => if max i.val j.val = k.val then 1 else 0

/-- The two inputs use the subset zeta matrix. The output matrix
subtracts the empty-set coefficient from the total. -/
def unionFactor : Factor 2 2 2 2 where
  left i j := if j.val ≤ i.val then 1 else 0
  right i j := if j.val ≤ i.val then 1 else 0
  out i j := if i = j then 1 else if i.val > j.val then -1 else 0

theorem union_exact : unionFactor.Exact unionBit := by
  unfold Factor.Exact
  decide

variable {p q s r b : Nat}

def matrixBlock (b : Nat) (M : Matrix p q) : Matrix (p^b) (q^b) :=
  fun i j => entry M (unindex i) (unindex j)

def factorBlock (b : Nat) (F : Factor p q s r) : Factor (p^b) (q^b) (s^b) (r^b) :=
  ⟨matrixBlock b F.left,matrixBlock b F.right,matrixBlock b F.out⟩

def tensorBlock (b : Nat) (T : Tensor3 p q s) : Tensor3 (p^b) (q^b) (s^b) :=
  fun i j k => Tensor.product b (fun a => T (unindex i a) (unindex j a) (unindex k a))

theorem factorBlock_exact {F : Factor p q s r} {T : Tensor3 p q s}
    (b : Nat) (ok : F.Exact T) : (factorBlock b F).Exact (tensorBlock b T) := by
  intro i j k
  have h := ok.power (unindex i) (unindex j) (unindex k)
  rw [Cyclic.sum_all] at h
  exact h

def unionBlockFactor (b : Nat) : Factor (2^b) (2^b) (2^b) (2^b) :=
  factorBlock b unionFactor

def unionBlock (b : Nat) : Tensor3 (2^b) (2^b) (2^b) :=
  tensorBlock b unionBit

theorem unionBlock_exact (b : Nat) : (unionBlockFactor b).Exact (unionBlock b) :=
  factorBlock_exact b union_exact

private theorem indicator_product (b : Nat) (P : Fin b → Prop) [DecidablePred P] :
    Tensor.product b (fun a => if P a then 1 else 0) =
      if ∀ a, P a then 1 else 0 := by
  induction b with
  | zero => rw [Tensor.product,ite_eq_left (fun a => Fin.elim0 a)]
  | succ b ih =>
    rw [Tensor.product,ih (fun a => P a.castSucc)]
    have all : (∀ a, P a) ↔ (∀ a : Fin b, P a.castSucc) ∧ P (Fin.last b) :=
      ⟨fun h => ⟨fun a => h _,h _⟩,fun h => Fin.lastCases h.2 h.1⟩
    by_cases h : ∀ a : Fin b, P a.castSucc <;> simp [all,h]

theorem unionBlock_eq (b : Nat) (i j k : Fin (2^b)) :
    unionBlock b i j k =
      if ∀ a : Fin b, max (unindex i a).val (unindex j a).val = (unindex k a).val
      then 1 else 0 :=
  indicator_product b (fun a =>
    max (unindex i a).val (unindex j a).val = (unindex k a).val)

theorem unionBlock_one (b : Nat) (i j k : Fin (2^b)) :
    unionBlock b i j k = 1 ↔
      ∀ a : Fin b, max (unindex i a).val (unindex j a).val = (unindex k a).val := by
  rw [unionBlock_eq]
  split <;> simp_all

theorem unionBlock_zero (b : Nat) (i j k : Fin (2^b)) :
    unionBlock b i j k = 0 ↔
      ¬∀ a : Fin b, max (unindex i a).val (unindex j a).val = (unindex k a).val := by
  rw [unionBlock_eq]
  split <;> simp_all

end MSSC.Kron
