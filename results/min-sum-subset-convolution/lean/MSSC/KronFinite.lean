import MSSC.KronGrouped

/-! Check a proposed integral factorization by enumerating triples of
word indices. The length test can reject a plan before any coefficients
are evaluated. No lower bound on the alphabet sizes is required. -/
namespace MSSC.Kron
variable {p q s k : Nat}

private def allWords (f : Word p k → Bool) : Bool :=
  (List.finRange (p^k)).all fun i => f (unindex i)

private theorem allWords_iff (f : Word p k → Bool) :
    allWords f = true ↔ ∀ x, f x = true := by
  rw [allWords,List.all_eq_true]
  constructor
  · intro h x
    simpa only [unindex_index] using h (index x) (List.mem_finRange _)
  · exact fun h i _ => h (unindex i)

def check (T : Tensor3 p q s) (A : Plan p q s k) : Bool :=
  allWords fun x : Word p k =>
    allWords fun y : Word q k =>
      allWords fun z : Word s k =>
        decide ((A.map (fun t => t.entry x y z)).sum =
          Tensor.product k (fun i => T (x i) (y i) (z i)))

theorem check_iff (T : Tensor3 p q s) (A : Plan p q s k) :
    check T A = true ↔ Tensor.Represents T A := by
  simp only [check,allWords_iff,decide_eq_true_eq,Tensor.Represents]

def accept (T : Tensor3 p q s) (B : Nat) (A : Plan p q s k) : Bool :=
  decide (A.length ≤ B^k) && check T A

theorem accept_iff (T : Tensor3 p q s) (B : Nat) (A : Plan p q s k) :
    accept T B A = true ↔ Tensor.Represents T A ∧ A.length ≤ B^k := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,check_iff,and_comm]

end MSSC.Kron
