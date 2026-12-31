import MSSC.PackInvariant
import MSSC.PackDispatch

/-! A common width for all prefix sums of an exponentially long
sequence of polynomial-bit vector increments. -/
namespace MSSC.Edition2
open RAM RAM.Flow Dense

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I} {k N : I → Nat}
    {f : Cursor k → Nat → Int}

def Thin (N : I → Nat) (f : I → Nat → Int) :=
  ∃ b, Poly N b ∧ ∀ i j, (f i j).natAbs ≤ 2^b i

theorem Thin.grow {z : I → Nat → Int} (h : Thin S.n z) (ctx : Extends S D q) :
    Thin D.n (fun i => z (q i)) := by
  obtain ⟨b,p,a⟩ := h
  exact ⟨_,p.grow ctx,fun _ => a _⟩

theorem add_bound {x y : Int} {a b : Nat} (h : x.natAbs ≤ 2^a) (k : y.natAbs ≤ 2^b) :
    (x+y).natAbs ≤ 2^(a+b+1) := by
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add
    (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    (Nat.le_trans k (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))))

def series (f : Cursor k → Nat → Int) (i : I) (u j : Nat) :=
  Pack.accum ((List.finRange (k i)).take u) (fun x => f ⟨i,x⟩ j)

theorem series_zero (f : Cursor k → Nat → Int) (i : I) (j : Nat) : series f i 0 j = 0 := by
  simp [series]

theorem series_next (f : Cursor k → Nat → Int) (x : Cursor k) (j : Nat) :
    series f x.1 (x.2.val+1) j = series f x.1 x.2.val j + f x j := by
  have le : x.2.val < (List.finRange (k x.1)).length := by simp
  rw [series,series,List.take_succ_eq_append_getElem le,Pack.accum_append]
  simp only [List.getElem_finRange,Pack.accum_cons,Pack.accum_nil,Int.add_zero]
  rfl

theorem series_last (f : Cursor k → Nat → Int) (i : I) (j : Nat) :
    series f i (k i) j = total (k i) (fun x => f ⟨i,x⟩ j) := by
  rw [series,List.take_of_length_le (by simp)]
  rfl

theorem Thin.series_bound (h : Thin (S.pick k).n f) (count : Reads S k) :
    ∃ b, Poly S.n b ∧ ∀ i s j, (series f i s j).natAbs ≤ 2^b i := by
  obtain ⟨b,⟨d,p⟩,cap⟩ := h
  refine ⟨fun i => (k i).log2+1+(S.n i+2)^d,
    (count.log_poly.add (Poly.const _ 1)).add ⟨d,fun _ => Nat.le_refl _⟩,?_⟩
  intro i s j
  rw [Nat.pow_add]
  apply Sparse.sum_magnitude
  · rw [List.length_take,List.length_finRange]
    exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_of_lt Nat.lt_log2_self)
  · intro x _
    exact Nat.le_trans (cap ⟨i,x⟩ j)
      (Nat.pow_le_pow_right (by decide) (p ⟨i,x⟩))

theorem Thin.total (h : Thin (S.pick k).n f) (count : Reads S k) :
    Thin S.n (fun i j => Dense.total (k i) fun x => f ⟨i,x⟩ j) := by
  obtain ⟨b,p,t⟩ := h.series_bound count
  exact ⟨b,p,fun i j => by dsimp only; rw [← series_last f i j];exact t _ _ _⟩

end MSSC.Edition2
