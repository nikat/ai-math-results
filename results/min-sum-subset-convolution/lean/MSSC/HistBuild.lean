import MSSC.HistLoop
import MSSC.HistInit

/-! Build one dense, residue-major tape from a sparse stream.
The caller may reuse the original records at another modulus. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}

variable {src cnt dst c : Nat} {xs : List (Point p n)}

def build (p src cnt dst : Nat) := Cmd.seq (init p src cnt dst) loop

def cost (p n Q M : Nat) := initCost p n Q + (18*M+1)

def Sound (L w : Nat) (xs : List (Point p n)) :=
  xs.length ≤ 2^L ∧ (∀ e ∈ xs, e.2.1.natAbs ≤ 2^w) ∧ (∀ e ∈ xs, e.2.2.natAbs ≤ 2^w)

def width (c n k L w : Nat) := max (c+n+2) (max (w+k+4) (L+w+2))

theorem build_eval
    (hs : 4 ≤ src ∧ src ≤ 9) (hc : 4 ≤ cnt ∧ cnt ≤ 9) (hd : 26 ≤ dst ∧ dst ≤ 28)
    (z : m 2 = 0) (o : m 3 = 1) (len : m 29 = n) (modulus : m 46 = Q)
    (ptr : m src = a) (rem : m cnt = xs.length) (base : m dst = y) (pos : 0 < p) (posQ : 0 < Q)
    (lo : 80 ≤ a) (out : 80 ≤ y) (last : Addr H W (a+3*xs.length)) (far : Addr H W (y+Q*p^n))
    (sep : y+Q*p^n ≤ a ∨ a+3*xs.length ≤ y)
    (read : Stream m a xs) (bounds : Sound L w xs)
    (dim : p ≤ 2^c) (fits : Q ≤ 2^k) (bits : width c n k L w ≤ W) :
    ∃ t, Eval H W (build p src cnt dst) m t (cost p n Q xs.length) ∧
      (∀ (i : Fin Q) (b : Word p n), t (y+(i.val*p^n+(index b).val)) =
        histogram posQ (bucket xs b) i) ∧
      (∀ j, j < 10 ∨ 25 < j → j < y ∨ y+Q*p^n ≤ j → t j = m j) := by
  obtain ⟨setup,data⟩ := Nat.max_le.mp bits
  obtain ⟨val,sum⟩ := Nat.max_le.mp data
  obtain ⟨size,keys,weights⟩ := bounds
  obtain ⟨s,clear,h,empty,keep⟩ := init_eval hs hc hd z o len modulus ptr rem base pos posQ
    lo out last far dim setup
  have cap : Capacity s y (Q*p^n) xs.length (2^w) (L+w) := by
    intro j hj top
    have eq : s j = 0 := by
      simpa only [Nat.add_sub_of_le hj] using empty (j-y) (by omega)
    rw [eq,Int.natAbs_zero,Nat.zero_add,Nat.pow_add]
    exact Nat.mul_le_mul_right _ size
  have fresh : Stream s a xs := stream_congr read
    (fun j hj top => keep j (by omega) (by omega))
  obtain ⟨t,run,ans⟩ := loop_eval posQ h fresh out lo far last sep keys weights fits val cap sum
  refine ⟨_,clear.seq run,?_,?_⟩
  · intro i b
    rw [ans _ (by unfold Keep; omega),increments_eq,empty _ (SliceK.column_lt i (index b).isLt),
      Int.zero_add]
  · intro j hj away
    rw [ans _ (by unfold Keep; omega),increments_outside posQ xs away,Int.add_zero,keep j hj away]

end MSSC.RAM.Flow.HistK
