import MSSC.ChooseDescriptions

/-! On a prescribed target layer, validity checks on the same slices
can be evaluated once per key. Both fields gain the same free bits. -/
namespace MSSC.Covering.Quota

variable {n : Nat} {ps checks : List (Part n)} {ts : List (Index n)}
  (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

/-- A test using only the two base masks and the requested slice counts. -/
def leftEnabled (ps checks : List (Part n)) : Bool :=
  checks.all fun q => ps.all fun p =>
    decide (q.positions = p.positions →
      q.quota + q.positions.countP (bitsOf (leftB m a g)) =
        p.quota + q.positions.countP (bitsOf (leftA m a g)))

theorem leftEnabled_iff (ps checks : List (Part n)) :
    leftEnabled m a g ps checks = true ↔
      ∀ q ∈ checks, ∀ p ∈ ps, q.positions = p.positions →
        q.quota + q.positions.countP (bitsOf (leftB m a g)) =
          p.quota + q.positions.countP (bitsOf (leftA m a g)) := by
  simp only [leftEnabled,List.all_eq_true,decide_eq_true_eq]

theorem left_counts {x : Index n} (sub : Supported (leftFree m a g) x)
    (is : List (Fin n)) :
    is.countP (bitsOf (moveLabel true (leftA m a g) (leftB m a g) x).1) +
      is.countP (bitsOf (leftB m a g)) =
    is.countP (bitsOf (moveLabel true (leftA m a g) (leftB m a g) x).2) +
      is.countP (bitsOf (leftA m a g)) := by
  have off (i : Fin n) (hi : leftFree m a g i = true) :
      bitsOf (leftA m a g) i = false ∧ bitsOf (leftB m a g) i = false := by
    have ea : bitsOf (leftA m a g) i = (m.D a i && bitsOf g i) := mask_bit _ _
    have eb : bitsOf (leftB m a g) i = (if m.D a i then !bitsOf g i else bitsOf g i) :=
      mask_bit _ _
    simp [leftFree] at hi
    simp [ea,eb,hi.1,hi.2]
  have bits (A : Index n) : bitsOf (mask fun i => bitsOf A i || bitsOf x i) =
      (fun i => bitsOf A i || bitsOf x i) := funext fun i => mask_bit _ i
  have valA := countP_move (A:=leftA m a g) (F:=leftFree m a g) (x:=x)
    (fun i h => (off i h).1) sub is
  have valB := countP_move (A:=leftB m a g) (F:=leftFree m a g) (x:=x)
    (fun i h => (off i h).2) sub is
  simp only [moveLabel,ite_true,bits,valA,valB]
  omega

theorem left_uniform (layer : ∀ T, T ∈ ts ↔ Layer ps T)
    (valid : ∀ E, m.valid E = true ↔ Layer checks E)
    (shared : ∀ q ∈ checks, ∃ p ∈ ps, q.positions = p.positions)
    (x : Index n) (sub : Supported (leftFree m a g) x)
    (mem : (moveLabel true (leftA m a g) (leftB m a g) x).2 ∈ ts) :
    m.valid (moveLabel true (leftA m a g) (leftB m a g) x).1 = true ↔
      leftEnabled m a g ps checks = true := by
  have target := (layer _).mp mem
  rw [valid,leftEnabled_iff]
  constructor
  · intro donor q hq p hp eq
    have same := left_counts m a g sub q.positions
    rw [donor q hq,eq,target p hp] at same
    rw [eq]
    exact same
  · intro enable q hq
    obtain ⟨p,hp,eq⟩ := shared q hq
    have same := left_counts m a g sub q.positions
    have yes := enable q hq p hp eq
    rw [eq,target p hp] at same
    rw [eq] at yes ⊢
    exact Nat.add_right_cancel (same.trans yes.symm)

/-- The left tape needs no separate uniformity assumption when each
validity check uses a slice of the target layer. -/
theorem leftDesc_exact (nd : (coordinates ps).Nodup) (ht : ts.Nodup)
    (cover : ∀ i, leftFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ T, T ∈ ts ↔ Layer ps T)
    (valid : ∀ E, m.valid E = true ↔ Layer checks E)
    (shared : ∀ q ∈ checks, ∃ p ∈ ps, q.positions = p.positions) :
    ((leftDesc m a g ps (leftEnabled m a g ps checks)).list true).Perm
      (Join.leftGroup m a ts g.val) :=
  leftDesc_perm m a g _ nd ht cover layer (left_uniform m a g layer valid shared)

end MSSC.Covering.Quota
