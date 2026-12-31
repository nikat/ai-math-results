import MSSC.FlowBasePtr
import MSSC.FlowRestore

/-!
Move the first 62 data cells away from literal working registers.
The fixed program also handles small inputs where some pairs hold
zeros from the unused part of memory.
-/
namespace MSSC.RAM.Flow.Pack
variable {H W n β r : Nat} {m u t : Mem} {f g : Table n}

def moveAll : Nat → Cmd
  | 0 => .skip
  | r+1 => .seq (moveAll r) (movePair (slot r))

structure Moving (n r : Nat) (m t : Mem) : Prop where
  zero : t 3 = 0
  dest : t 25 = ↑(base n + 2*r : Nat)
  kept : ∀ i, Kept i → i ≠ 25 → (i < base n ∨ base n + 2*r ≤ i) → t i = m i
  moved : ∀ j, j < r → t (base n + 2*j) = left (m (slot j)) ∧
    t (base n + 2*j + 1) = right (m (slot j))

theorem moveAll_eval (small : r ≤ 31) (z : m 3 = 0) (dst : m 25 = base n)
    (packed : ∀ j, j < 31 →
      m (slot j) = pair (u (slot j)) (u (slot j+1)))
    (bound : ∀ i, 2 ≤ i → (u i).natAbs ≤ 2^β)
    (last : Addr H W (base n + 62)) (bits : 4*β+14 ≤ W) :
    ∃ t k, k ≤ r*(22*β+83) ∧ Eval H W (moveAll r) m t k ∧ Moving n r m t := by
  have far := base_room n
  induction r with
  | zero =>
    refine ⟨m,0,by simp,.skip _,z,?_,fun _ _ _ _ => rfl,?_⟩
    · simpa using dst
    · intro j hj; omega
  | succ r ih =>
    obtain ⟨s,k,cap,h,inv⟩ := ih (by omega)
    have source : s (slot r) = pair (u (slot r)) (u (slot r+1)) := by
      rw [inv.kept _ (Or.inl (by unfold slot; omega)) (by unfold slot; omega)
        (Or.inl (by unfold slot; omega)),packed r (by omega)]
    obtain ⟨t,l,cl,ev,x,y,next,zero,rest⟩ :=
      movePair_eval (by omega) (last.down (by omega))
        (last.down (by unfold slot; omega)) inv.zero source inv.dest bits
        (bound _ (by unfold slot; omega)) (bound _ (by unfold slot; omega))

    refine ⟨t,k+l,?_,h.seq ev,zero,?_,?_,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add cap cl
    · rwa [show base n+2*(r+1) = base n+2*r+2 by omega]
    · intro i hi ne out
      rw [rest i hi ne (by omega) (by omega),inv.kept i hi ne (by omega)]
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt
      · subst j
        rw [packed r (by omega),left_pair,right_pair]
        exact ⟨x,y⟩
      · rw [rest (base n+2*j) (Or.inr (Or.inr (by omega))) (by omega) (by omega) (by omega),
          rest (base n+2*j+1) (Or.inr (Or.inr (by omega))) (by omega) (by omega) (by omega)]
        exact inv.moved j lt

end MSSC.RAM.Flow.Pack
