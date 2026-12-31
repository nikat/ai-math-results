import MSSC.PackDenseCapacity

/-! Index a source through a readable parameter, preserving all old
expressions across an extension of the heap. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J U : Type} {S : Scope I} {D : Scope J} {F : Scope U}
  {q : J → I} {y : U → J} {k : I → Nat} {j : ∀ u, Fin (k (q u))}

def Extends.trans (a : Extends S D q) (b : Extends D F y) :
    Extends S F (fun u => q (y u)) :=
  ⟨fun t => b.var (a.var t),fun u t => (b.arg u (a.var t)).trans (a.arg _ t),
    fun u => (b.size u).trans (a.size _),fun u => Nat.le_trans (a.high (y u)) (b.high u),
    fun u i hi => (b.data u i (Nat.lt_of_lt_of_le hi (a.high _))).trans (a.data _ i hi)⟩

def Extends.cursor (a : Extends S D q) (j : ∀ u, Fin (k (q u))) :
    Extends (S.pick k) (D.bind (fun u => ↑(j u).val)) (fun u => ⟨q u,j u⟩) :=
  ⟨Option.map a.var,by intro u t; cases t with
    | none => rfl
    | some t => exact a.arg _ _,a.size,a.high,a.data⟩

theorem Read.useCursor {v : Cursor k → Int}
    (h : Read (S.pick k) v) (a : Extends S D q) (idx : Reads D (fun u => (j u).val)) :
    Read D (fun u => v ⟨q u,j u⟩) :=
  (Read.scan idx |>.use (h.grow (a.cursor j))).read (.const _ _)

theorem Reads.useCursor {v : Cursor k → Nat}
    (h : Reads (S.pick k) v) (a : Extends S D q) (idx : Reads D (fun u => (j u).val)) :
    Reads D (fun u => v ⟨q u,j u⟩) :=
  Read.useCursor (v:=fun i => v i) (j:=j) h a idx

theorem Write.grow {v : I → Mem} {T H : I → Nat}
    (w : Write S v T) (high : ∀ i, S.h i ≤ H i) : Write (S.grow H) v T := by
  intro P
  obtain ⟨r,le,cmd⟩ := w ⟨P.get,P.r,P.low⟩
  refine ⟨r,le,?_⟩
  intro b hb
  obtain ⟨c,W,hw,run⟩ := cmd b hb
  refine ⟨c,W,hw,?_⟩
  intro i m hm
  obtain ⟨z,l,lt,ev,done⟩ := run i m ⟨hm.regs,hm.heap⟩
  exact ⟨z,l,lt,ev.mono (Nat.add_le_add_left (high i) _) (Nat.le_refl _),done⟩

namespace Sparse

theorem Fields.useCursor {p : Nat} {m : I → Nat}
    {v : ∀ i : Cursor k, Suffix.Record p (m i.1)}
    (f : Fields (S.pick k) (fun i => m i.1) v)
    (a : Extends S D q) (idx : Reads D (fun u => (j u).val)) :
    Fields D (fun u => m (q u)) (fun u => v ⟨q u,j u⟩) :=
  ⟨f.letter.useCursor (j:=j) a idx,f.suffix.useCursor (j:=j) a idx,
    f.key.useCursor (j:=j) a idx,f.value.useCursor (j:=j) a idx⟩

end Sparse
end MSSC.Edition2
