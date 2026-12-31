import MSSC.RingRow

/-! Maintain the input tapes and the completed columns of the transpose
as the rank-word cursor advances. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

variable {f g : Nat → Int}

def step (u : Nat) := Cmd.seq (row u) advance

def Fixed (j : Nat) := Cell j ∧ (j < 71 ∨ 74 < j)

instance (j : Nat) : Decidable (Fixed j) := by unfold Fixed; infer_instance

def Stable (x v V b L : Nat) (m t : Mem) :=
  ∀ j, Fixed j → Outside x v V j → j < b ∨ b+L ≤ j → t j = m j

structure Panel (H W a b c R L : Nat) : Prop where
  left : Buffers H W a b R
  right : Buffers H W c b R
  first : L ≤ a
  second : L ≤ c
  dest : L ≤ b

structure Progress (a b c x y z v Q N i r : Nat) (f g : Nat → Int) (m : Mem) : Prop where
  ptr : Pointers x y z v m
  len : m 46 = Q
  stride : m 69 = N
  rem : m 71 = r
  src : m 72 = ↑(a+i*Q : Nat)
  other : m 73 = ↑(c+i*Q : Nat)
  dst : m 74 = ↑(b+i : Nat)
  left : Tape a (Q*N) f m
  right : Tape c (Q*N) g m
  done : ∀ j, j < i → ∀ l : Fin Q, m (b+(l.val*N+j)) = inter Q N f g (l.val*N+j)

theorem Progress.final (h : Progress a b c x y z v Q N N 0 f g m) (rows : 0 < N) :
    Tape b (Q*N) (inter Q N f g) m := by
  intro j hj
  let l : Fin Q := ⟨j/N,(Nat.div_lt_iff_lt_mul rows).mpr hj⟩
  have eq : l.val*N+j%N = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j N
  simpa only [eq] using h.done (j%N) (Nat.mod_lt _ rows) l

private theorem skip_old {l : Nat} (hj : i < N) (hl : l < i) (t s : Nat) :
    b+(t*N+l) ≠ b+i+s*N := by
  intro eq
  have h : t*N+l = s*N+i := by omega
  have e := congrArg (·%N) h
  rw [Nat.mul_comm t, Nat.mul_comm s, Nat.mul_add_mod,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (show l < N by omega),Nat.mod_eq_of_lt hj] at e
  omega


theorem next_state (room : Scratch H W x y z v V) (layout : Panel H W a b c R (v+2*V))
    (cap : Q*N ≤ R) (hi : i < N) (h : Progress a b c x y z v Q N i (r+1) f g m)
    (na : t 72 = ↑(a+i*Q+Q : Nat)) (nc : t 73 = ↑(c+i*Q+Q : Nat))
    (nb : t 74 = ↑(b+i+1 : Nat)) (rem : t 71 = r)
    (answer : ∀ l : Fin Q, t (b+i+l.val*N) =
      Cyclic.convolution (fun j => f (i*Q+j.val)) (fun j => g (i*Q+j.val)) l)
    (save : ∀ j, Fixed j → Outside x v V j → (∀ l : Fin Q, j ≠ b+i+l.val*N) → t j = m j) :
    Progress a b c x y z v Q N (i+1) r f g t ∧ Stable x v V b (Q*N) m t := by
  have lx := room.start
  have lv := room.low.2.2
  have ax := layout.first
  have bx := layout.dest
  have cx := layout.second
  have reg (j : Nat) (hj : Fixed j) (lo : j < 80) : t j = m j :=
    save j hj (.inl (by omega)) (by intro l; omega)
  have safe : Stable x v V b (Q*N) m t := by
    intro j hj away e
    apply save j hj away
    intro l
    have := column_lt l hi
    omega
  obtain ⟨px,py,pz,pv⟩ := h.ptr
  refine ⟨⟨⟨(reg _ (by decide) (by decide)).trans px,(reg _ (by decide) (by decide)).trans py,
    (reg _ (by decide) (by decide)).trans pz,(reg _ (by decide) (by decide)).trans pv⟩,
    (reg _ (by decide) (by decide)).trans h.len,(reg _ (by decide) (by decide)).trans h.stride,
    rem,?_,?_,?_,?_,?_,?_⟩,safe⟩
  · rwa [Nat.succ_mul,← Nat.add_assoc]
  · rwa [Nat.succ_mul,← Nat.add_assoc]
  · rwa [← Nat.add_assoc]
  · intro j hj
    have := layout.left.sep
    exact (safe _ (by unfold Fixed Cell reserved; omega) (.inr (by omega)) (by omega)).trans
      (h.left j hj)
  · intro j hj
    have := layout.right.sep
    exact (safe _ (by unfold Fixed Cell reserved; omega) (.inr (by omega)) (by omega)).trans
      (h.right j hj)
  · intro j hj l
    by_cases eq : j = i
    · subst j
      rw [inter_get _ _ hi l,show b+(l.val*N+i) = b+i+l.val*N by omega,answer]
    · exact (save _ (by unfold Fixed Cell reserved; omega) (.inr (by omega))
        (fun s => skip_old hi (by omega) _ s.val)).trans (h.done j (by omega) l)

end MSSC.RAM.Flow.RingK
