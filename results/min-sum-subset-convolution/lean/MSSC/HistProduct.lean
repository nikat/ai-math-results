import MSSC.HistPair
import MSSC.HistRate

/-! The dense tapes are a representation of record lists. All residues
are answered simultaneously, including negative targets. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}
open SliceK RingK FoldK
variable {s x c d z v : Nat} {xs : List (Point p n)} {ys : List (Point q n)}
variable {F : Factor p q s r} {T : Tensor3 p q s}

def Output (Q b : Nat) (T : Tensor3 p q s) (xs : List (Point p n)) (ys : List (Point q n))
    (pos : 0 < Q) (m : Mem) :=
  ∀ (z : Word s n) (target : Int),
    m (b+((index z).val*Q+(key pos target).val)) = recordSum Q T xs ys z target

private def tape (pos : 0 < Q) (xs : List (Point p n)) (i : Fin Q) (b : Word p n) :=
  histogram pos (bucket xs b) i

private theorem tape_bound (pos : 0 < Q) (h : Sound L w xs) :
    BoundedTape (Q*p^n) (L+w) (copiesOf (tape pos xs)) :=
  bounded_copiesOf _ (fun i a =>
    histogram_bound pos (bucket_length h.1 a) (bucket_weights h.2.2 a) i)

theorem product_eval (ok : F.Exact T)
    (room : Scratch H W x y z v V) (main : Quartet H W a b c d R)
    (ax : v+2*V ≤ a) (bx : v+2*V ≤ b) (cx : v+2*V ≤ c) (dx : v+2*V ≤ d)
    (cap : Q*volume p q s r n ≤ R) (space : block u Q ≤ V)
    (ptr : Pointers x y z v m) (args : Inputs a b c d n m) (len : m 46 = Q)
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (hx : Sound L w xs) (hy : Sound L w ys)
    (src : InputsAt p n Q a pos xs m) (other : InputsAt q n Q c pos ys m)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : groupWidth F.widthConstant n u Q k (L+w) ≤ W) :
    ∃ t l, l ≤ groupCost p q s r n Q u k ∧ Eval H W (group u F) m t l ∧
      Output Q b T xs ys pos t ∧
      (∀ j, protectedCell j → Outside x v V j → Clear a b c d R j → t j = m j) := by
  obtain ⟨t,l,cost,ev,out,safe⟩ :=
    group_eval F room main ax bx cx dx cap space ptr args len p₀ q₀ r₀ pos digit
      (tape_bound pos hx) (tape_bound pos hy)
      ((tape_copiesOf_iff _).mpr src) ((tape_copiesOf_iff _).mpr other) dim fits bits
  refine ⟨_,_,cost,ev,?_,safe⟩
  intro z target
  have lt : (index z).val*Q+(key pos target).val < Q*s^n := by
    rw [Nat.mul_comm Q]
    exact column_lt (index z) (key pos target).isLt
  rw [out _ lt,inter_value]
  simp only [copiesOf_get]
  exact (Factor.ringContract_match ok pos (bucket xs) (bucket ys) z target).trans
    (matched_sum Q T xs ys z target)

end MSSC.RAM.Flow.HistK
