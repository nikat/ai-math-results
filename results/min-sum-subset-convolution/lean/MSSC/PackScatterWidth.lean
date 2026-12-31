import MSSC.PackScatterMath

/-! A polynomial bound on the width of every intermediate cell is
derived from the read interface, including for lists of exponential length. -/
namespace MSSC.Edition2.Scatter
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {xs : I → List (Nat × Int)}

structure Contributions (S : Scope I) (xs : I → List (Nat × Int)) : Prop where
  count : Reads S (fun i => (xs i).length)
  get : ∀ {U : Type} {D : Scope U} {q : U → I}, View S D q →
    ∀ {j : U → Nat}, Reads D j → (∀ i, j i < (xs (q i)).length) →
      Reads D (fun i => ((xs (q i))[j i]?.getD (0,0)).1) ∧
        Read D (fun i => ((xs (q i))[j i]?.getD (0,0)).2)

theorem Contributions.view (g : Contributions S xs) {U : Type} {D : Scope U} {q : U → I}
    (h : View S D q) : Contributions D (fun i => xs (q i)) :=
  ⟨g.count.view h,fun sub => g.get (h.trans sub)⟩

theorem Contributions.size (g : Contributions S xs) :
    Poly S.n (fun i => (xs i).length.log2+1) :=
  g.count.short.le fun i => by change _ ≤ (xs i).length.log2+2; omega

theorem Contributions.width (g : Contributions S xs) :
    ∃ b, Poly S.n b ∧ ∀ i x, x ∈ xs i → x.2.natAbs ≤ 2^b i := by
  let k := fun i => (xs i).length
  have ctx := View.pick S k
  obtain ⟨_,val⟩ := g.get ctx g.count.index (fun i => i.2.isLt)
  obtain ⟨d,h⟩ := val.short
  refine ⟨fun i => (S.n i+2)^d,⟨d,fun _ => Nat.le_refl _⟩,?_⟩
  intro i x hx
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp hx
  have u : word ((xs i)[j]?.getD (0,0)).2 ≤ (S.n i + 2)^d := h ⟨i,j,lt⟩
  rw [List.getElem?_eq_getElem lt] at u
  exact size_of_data u

theorem accum_bound {m : Mem} {base L w b d : Nat} {xs : List (Nat × Int)}
    (old : ∀ j, j < L → (m (base + j)).natAbs ≤ 2^w)
    (cap : ∀ x ∈ xs, x.2.natAbs ≤ 2^b) (count : xs.length ≤ 2^d)
    (t : Nat) {j : Nat} (lt : j < L) :
    (accum m base L (xs.take t) (base+j)).natAbs ≤ 2^(w+(d+b)+1) := by
  rw [at_index m base _ lt]
  have sm := sum_bound (xs:=xs.take t) (w:=b)
    (fun x hx => cap _ (List.mem_of_mem_take hx)) j
  have len : (xs.take t).length ≤ 2^d := by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_right ..) count
  have first : (m (base+j)).natAbs ≤ 2^(w+(d+b)) :=
    Nat.le_trans (old _ lt) (Nat.pow_le_pow_right (by decide) (by omega))
  have second : (sum (xs.take t) j).natAbs ≤ 2^(w+(d+b)) := by
    refine Nat.le_trans sm (Nat.le_trans (Nat.mul_le_mul_right _ len) ?_)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add first second)

end MSSC.Edition2.Scatter
