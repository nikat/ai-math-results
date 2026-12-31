import MSSC.RingStep

/-! Run one cyclic product and advance all three cursors. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

variable {f g : Nat → Int}

theorem step_eval (room : Scratch H W x y z v V) (layout : Panel H W a b c R (v+2*V))
    (cap : Q*N ≤ R) (space : block u Q ≤ V) (pos : 0 < Q) (digit : 0 < u)
    (hf : BoundedTape (Q*N) w f) (hg : BoundedTape (Q*N) w g)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k) (bits : rowWidth u Q k w ≤ W)
    (sum : i+(r+1) = N) (h : Progress a b c x y z v Q N i (r+1) f g m) :
    ∃ t l, l ≤ rowCost u Q k+6 ∧ Eval H W (step u) m t l ∧ t 2 = 0 ∧
      Progress a b c x y z v Q N (i+1) r f g t ∧ Stable x v V b (Q*N) m t := by
  have hi : i < N := by omega
  have til := Nat.mul_le_mul_right Q hi
  rw [Nat.succ_mul,Nat.mul_comm N] at til
  have cnt := Nat.le_mul_of_pos_left N pos
  have la : Addr H W (a+i*Q+Q) := layout.left.last.down (by omega)
  have lc : Addr H W (c+i*Q+Q) := layout.right.last.down (by omega)
  have lb : Addr H W (b+i+Q*N) := layout.left.far.down (by omega)
  have ax := layout.first
  have bx := layout.dest
  have cx := layout.second
  have lv := room.low.2.2
  obtain ⟨s,l,time,ev,answer,fr⟩ := row_eval
    (f:=fun j => f (i*Q+j.val)) (g:=fun j => g (i*Q+j.val))
    room space h.ptr h.len h.src h.other h.dst h.stride (by omega) (by omega) (by omega)
    la lc lb pos digit (by omega) (fun j => hf _ (by omega)) (fun j => hg _ (by omega))
    (fun j => by rw [Nat.add_assoc]; exact h.left _ (by omega))
    (fun j => by rw [Nat.add_assoc]; exact h.right _ (by omega)) dim fits bits
  have lx := room.start
  have same (j : Nat) (hj : Cell j) (low : j < 80) : s j = m j :=
    fr j hj (.inl (by omega)) (by intro l; omega)
  obtain ⟨t,adv,zero,_,na,nc,nb,rem,keep⟩ := advance_eval room.regs
    ((same _ (by decide) (by decide)).trans h.src)
    ((same _ (by decide) (by decide)).trans h.other)
    ((same _ (by decide) (by decide)).trans h.dst)
    ((same _ (by decide) (by decide)).trans h.rem)
    ((same _ (by decide) (by decide)).trans h.len)
    la lc (lb.down (by omega)) (lb.down (by omega))
  refine ⟨_,_,Nat.add_le_add_right time _,ev.seq adv,zero,?_⟩
  apply next_state room layout cap hi h na nc nb rem
  · intro j
    exact (keep _ (by omega)).trans (answer j)
  · intro j hj away untouched
    exact (keep j (by unfold Fixed Cell reserved at hj; omega)).trans (fr _ hj.1 away untouched)

end MSSC.RAM.Flow.RingK
