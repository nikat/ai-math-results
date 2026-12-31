import MSSC.PackSparseRead

/-! A sparse record enumerator gives a physical stream with all
indexing and data widths charged to the generated RAM program. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank MSSC.Edition2.Suffix

variable {I : Type} {S D : Scope I} {p k : Nat} {m d base : I → Nat}
    {xs : ∀ i, List (Record p (m i))}
    (h : 0 < k) (a : Fin p)

def emitted (mem : I → Mem) (base d : I → Nat)
    (xs : ∀ i, List (Record p (m i))) (i : I) :=
  region (mem i) (base i) (3*(xs i).length) (entry h a (d i) (xs i))

theorem Generator.write (g : Generator S m xs) (e : Extends S D id)
    (len : Reads S m) (r : Reads S d) (size : Poly S.n d)
    (addr : Reads S base) (lo : ∀ i, S.h i ≤ base i)
    (hi : ∀ i, base i+3*(xs i).length ≤ D.h i) :
    Write D (emitted h a D.data base d xs) (fun i => 3*(xs i).length) := by
  let n := fun i => 3*(xs i).length
  have c : Reads S n := (Reads.const _ 3).mul g.count
  apply Write.generate (f:=fun i => entry h a (d i) (xs i)) e addr c lo hi
  have ctx := View.pick S n
  have less (j : Cursor n) : j.2.val/3 < (xs j.1).length := by
    have t := j.2.isLt
    unfold n at t
    omega
  let ix := fun j : Cursor n => (⟨j.2.val/3,less j⟩ : Fin (xs j.1).length)
  have f := g.get ctx (j:=ix) (c.index.div (.const _ 3))
  have triple := f.triple h a (len.view ctx) (r.view ctx) (size.view ctx)
  apply (triple.field_read (c.index.mod (.const _ 3))).congr
  intro j
  rw [entry,dite_eq_left (less j)]
  rfl

theorem Generator.width (g : Generator S m xs)
    (len : Reads S m) (r : Reads S d) (size : Poly S.n d) :
    ∃ B, Poly S.n B ∧ ∀ i, HistK.Sound (B i) (B i) (points h a (d i) (xs i)) := by
  let n := fun i => (xs i).length
  have ctx := View.pick S n
  have f := g.get ctx (j:=fun i => i.2) g.count.index
  have t := f.triple h a (len.view ctx) (r.view ctx) (size.view ctx)
  obtain ⟨u,h₁⟩ := t.key.short
  obtain ⟨v,h₂⟩ := t.value.short
  obtain ⟨w,h₀⟩ := g.count.short
  let B := fun i => (S.n i+2)^w+((S.n i+2)^u+(S.n i+2)^v)
  have c (k : Nat) : Poly S.n (fun i => (S.n i+2)^k) := ⟨k,fun _ => Nat.le_refl _⟩
  refine ⟨B,(c w).add ((c u).add (c v)),?_⟩
  intro i
  have pos (j : Fin (xs i).length) :
      (point h a (d i) ((xs i).get j)).2.1.natAbs ≤ 2^B i ∧
      (point h a (d i) ((xs i).get j)).2.2.natAbs ≤ 2^B i := by
    have a₁ := h₁ ⟨i,j⟩
    have a₂ := h₂ ⟨i,j⟩
    exact ⟨size_of_data (Nat.le_trans a₁
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..))),
      size_of_data (Nat.le_trans a₂ (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)))⟩
  refine ⟨?_,?_,?_⟩
  · rw [points_length]
    exact size_of_data (x:=↑(xs i).length) (Nat.le_trans (h₀ i) (Nat.le_add_right ..))
  all_goals
    intro e he
    simp only [points,items,List.mem_map] at he
    obtain ⟨_,⟨_,⟨x,mem,rfl⟩,rfl⟩,rfl⟩ := he
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp mem
    subst x
    first | exact (pos j).1 | exact (pos j).2

end MSSC.Edition2.Sparse
