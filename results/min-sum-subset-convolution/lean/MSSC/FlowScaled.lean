import MSSC.FlowQuot

/-! Scratch arrays containing the prefix and next digit in one word.
Each array has one cell per subset, after the relocated inputs. -/
namespace MSSC.RAM.Flow.Scale
open Pack Refine

variable {n β k W : Nat} {f g : Table n} {m t : Mem}

def start (n : Nat) := base n + 2*2^n
def word (β k : Nat) (f : Table n) (i : Index n) : Int :=
  2*pref β k f i + bit β k f i

structure Scaled (β k : Nat) (f g : Table n) (m : Mem) : Prop extends Current β k f g m where
  lword : ∀ i : Index n, m (start n+i.val) = word β k f i
  rword : ∀ i : Index n, m (start n+2^n+i.val) = word β k g i

theorem word_parts (β k : Nat) (f : Table n) (i : Index n) :
    word β k f i / 2 = pref β k f i ∧ word β k f i % 2 = bit β k f i := by
  have h := bit_bound β k f i
  unfold IsDigit at h
  unfold word
  omega

theorem preserve (curr : Current β k f g m)
    (eq : ∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j ∧ j < start n → t j = m j) :
    Current β k f g t := by
  have room := base_room n
  refine ⟨curr.arrays.frame ?_,(eq 8 (by omega)).trans curr.left,
    (eq 9 (by omega)).trans curr.level,?_⟩
  · intro i hi
    unfold Copy.Protected at hi
    exact eq i (by unfold start; omega)
  · intro i
    have := i.isLt
    change MinimumOn _ _ (t (recordAddr n i.val))
    rw [eq _ (by unfold recordAddr start; omega)]
    exact curr.minima i

theorem input_data (arr : Copy.Arrays β f g m) (hf : Bounded β f) (hg : Bounded β g)
    (hk : k ≤ β) (width : β+4 ≤ W) (i : Nat) (hi : i < 2*2^n) :
    let x := m (base n+i)
    Data W x ∧ Data W (x+2^β) ∧ Data W ((x+2^β)/2^(β-k)) := by
  apply quot_data _ hk width
  by_cases h : i < 2^n
  · rw [arr.left ⟨i,h⟩]
    exact hf _
  · let j : Index n := ⟨i-2^n,by omega⟩
    rw [show base n + i = base n + 2^n + j.val by simp only [j]; omega,arr.right j]
    exact hg _

theorem scaled_of_shift (curr : Current β k f g t)
    (arr : Copy.Arrays β f g m) (hf : Bounded β f) (hg : Bounded β g) (hk : k ≤ β)
    (shifted : ∀ i, i < 2*2^n → t (start n+i) = (m (base n+i)+2^β)/2^(β-k)) :
    Scaled β k f g t := by
  refine ⟨curr,?_,?_⟩
  · intro i
    have := i.isLt
    rw [shifted _ (by omega),arr.left i,quot_eq hf hk i]
    rfl
  · intro i
    have := i.isLt
    rw [Nat.add_assoc,shifted _ (by omega),← Nat.add_assoc,arr.right i,quot_eq hg hk i]
    rfl

end MSSC.RAM.Flow.Scale
