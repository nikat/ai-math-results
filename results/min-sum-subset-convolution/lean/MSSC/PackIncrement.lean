import MSSC.PackSeriesBound

/-! An array increment may leave arbitrary intermediate data in
the interval before its destination. The caller controls the actual
heap limit and the width of the existing array entries. -/
namespace MSSC.Edition2
open Dense.Contraction RAM RAM.Flow

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I}
    {dest L T H : I → Nat} {f g : I → Nat → Int}

structure Increment (S : Scope I) (dest L T : I → Nat) (f : I → Nat → Int) : Prop where
  width : Thin S.n f
  run : ∀ {U : Type} {D : Scope U} {q : U → I}, Borrow S D q →
    ∀ {H : U → Nat}, Dense.Contraction.Array D (fun u => dest (q u)) (fun u => L (q u)) H →
      ∃ out, Write (D.grow H) out (fun u => T (q u)) ∧
        Effect D (fun u => dest (q u)) (fun u => L (q u)) (fun u => f (q u)) out

namespace Increment

theorem borrow (h : Increment S dest L T f) (ctx : Borrow S D q) :
    Increment D (fun i => dest (q i)) (fun i => L (q i)) (fun i => T (q i))
      (fun i => f (q i)) :=
  ⟨h.width.grow ctx.toExtends,fun ref => h.run (ctx.trans ref)⟩

theorem write (h : Increment S dest L T f) (area : Dense.Contraction.Array S dest L H) :
    ∃ out, Write (S.grow H) out T ∧ Effect S dest L f out :=
  h.run (Borrow.self S) area

theorem congr (h : Increment S dest L T f) (eq : ∀ i j, f i j = g i j) :
    Increment S dest L T g :=
  (funext fun i => funext (eq i) : f=g) ▸ h

theorem mono {A : I → Nat} (h : Increment S dest L T f) (le : ∀ i, T i ≤ A i) :
    Increment S dest L A f := by
  refine ⟨h.width,?_⟩
  intro U D q ctx H area
  obtain ⟨out,cmd,eff⟩ := h.run ctx area
  exact ⟨out,cmd.mono (fun _ => le _),eff⟩

variable {k : I → Nat} {v : Cursor k → Nat → Int}

def Current (S : Scope I) (dest L : I → Nat) (v : Cursor k → Nat → Int)
    (i : I) (s : Nat) (m : Mem) :=
  (∀ j, j < L i → m (dest i+j) = S.data i (dest i+j)+series v i s j) ∧
  (∀ j, j < S.h i ∨ dest i+L i ≤ j → m j = S.data i j)

def state (S : Scope I) (dest L : I → Nat) (v : Cursor k → Nat → Int) :=
  S.moment k (Current S dest L v)

def before (S : Scope I) (dest L : I → Nat) (v : Cursor k → Nat → Int) :
    Borrow S (state S dest L v) (fun i => i.point.1) :=
  ⟨⟨some,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
    fun i j hj => i.safe.2 j (.inl hj)⟩,fun _ => rfl⟩

def cursor (S : Scope I) (dest L : I → Nat) (v : Cursor k → Nat → Int) :
    Borrow (S.pick k) (state S dest L v) Moment.point :=
  ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
    fun i j hj => i.safe.2 j (.inl hj)⟩,fun _ => rfl⟩

theorem initial (S : Scope I) (dest L : I → Nat) (v : Cursor k → Nat → Int) (i : I) :
    Current S dest L v i 0 (S.data i) :=
  ⟨fun _ _ => by rw [series_zero,Int.add_zero],fun _ _ => rfl⟩

theorem space (area : Dense.Contraction.Array S dest L H) (count : Reads S k)
    (inc : Thin (S.pick k).n v) :
    Dense.Contraction.Array (state S dest L v) (fun i => dest i.point.1)
      (fun i => L i.point.1) (fun i => H i.point.1) := by
  have src := (before S dest L v).toExtends
  refine ⟨area.start.grow src,area.output.grow src,area.len.grow src,fun _ => area.room _,
    fun _ => area.reg _,fun i j hj =>
      (i.safe.2 j (.inl (Nat.lt_of_lt_of_le hj (area.reg i.point.1)))).trans (area.init _ _ hj),?_⟩
  obtain ⟨b,p,old⟩ := area.bound
  obtain ⟨w,c,limit⟩ := inc.series_bound count
  refine ⟨_,((p.add c).add (Poly.const _ 1)).grow src,?_⟩
  intro i j hj
  change (i.cell _).natAbs ≤ _
  rw [i.safe.1 j hj]
  exact add_bound (old _ j hj) (limit ..)

end Increment
end MSSC.Edition2
