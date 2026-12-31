import MSSC.RadixLoop
import MSSC.RadixEncode

/-!
One sweep fills an entire cube of radix powers. Each address has a
single destination. Since the source array ends before the destination
array, earlier writes cannot change a later input word.
-/
namespace MSSC.RAM.Flow.Radix
open Suffix Butterfly

variable {n β k H W src dst : Nat} {m t : Mem} {f : Table n}

def fill (β k : Nat) (f : Table n) (dst : Nat) : Spec n where
  cells a j := 64 ≤ j ∧ j = dst + offset a
  val a _ := radix n ^ key β k f a
  far _ _ h := h.1
  disjoint _ _ _ ha hb := Nat.add_left_cancel (ha.2.symm.trans hb.2)

theorem fill_miss (β k : Nat) (f : Table n) {j dst : Nat}
    (away : j < dst ∨ dst+2^n ≤ j) : ∀ a, ¬ (fill β k f dst).cells a j := by
  intro a cell
  have eq : j = dst+offset a := cell.2
  have lt := offset_lt a
  omega

theorem fill_holds (far : 64 ≤ dst)
    (out : ∀ a j, (fill β k f dst).cells a j → t j = (fill β k f dst).val a j) :
    Holds t dst (encoded β k f) := by
  intro a
  rw [encoded,Cube.atMask_init]
  exact out a _ ⟨Nat.le_trans far (Nat.le_add_right _ _),rfl⟩

theorem fill_action (input : ∀ i : Index n, m (src+i.val) = Scale.word β k f i)
    (far : 64 ≤ src) (sep : src+2^n ≤ dst) (last : Addr H W (dst+2^n))
    (high : 256*2^n ≤ H) (bits : 3*n+2*payload n k+14 ≤ W) :
    Action (fill β k f dst) encode k src dst H W (48*n+16*k+128) m := by
  intro a u cursor num old
  have lt := offset_lt a
  have val : u (src+offset a) = Scale.word β k f (ix a) := by
    rw [old _ (by omega) (fill_miss β k f (Or.inl (by omega)))]
    exact input (ix a)
  obtain ⟨v,l,cost,ev,data,frame,base⟩ := encode_eval a cursor.toBase cursor.src
    cursor.dst num val far sep last high bits
  refine ⟨v,l,cost,ev,(frame 26 (by decide) (by decide) (by omega)).trans num,?_,?_⟩
  · intro j cell
    rw [show j = dst+offset a from cell.2]
    exact data
  · intro j hj miss
    by_cases eq : j = 32
    · subst j; exact base
    · apply frame _ (by unfold Stable at hj; omega) hj.2
      intro hit
      exact miss ⟨by omega,hit⟩

end MSSC.RAM.Flow.Radix
