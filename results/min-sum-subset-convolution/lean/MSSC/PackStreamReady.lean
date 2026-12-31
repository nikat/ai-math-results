import MSSC.PackStreamPair

/-! Obtain the bank's actual source and bit bounds from the entry
programs. No list or size certificate resides on the input tape. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {I : Type} {S : Scope I} {a b c K J digit : Nat}
    {Z : CyclicBank.Plan a b c K J digit} {f : I → Task a b} {H : I → Nat}

def within (S : Scope I) (f : I → Task a b) (out : I → Mem) :=
  ∀ i j, j < S.h i ∨ (f i).base ≤ j → out i j = S.data i j

theorem within.extend {out : I → Mem} (h : within S f out)
    (room : ∀ i, Room Z (f i) (S.h i) (H i)) :
    Nonempty (Extends S ((S.grow H).update out) id) :=
  ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun i => (room i).top.2.2.2.2.2.2.1,
    fun i j hj => h i j (.inl hj)⟩⟩

theorem Supply.prepare (g : Supply S f) (room : ∀ i, Room Z (f i) (S.h i) (H i)) :
    ∃ out B, Write (S.grow H) out (fun i => (f i).D) ∧ within S f out ∧
      Poly S.n B ∧ ∀ i, Ready Z (f i) (H i) (B i) (out i) := by
  let l := emitted Z.hk Z.a₀ S.data (fun i => (f i).x) (fun i => (f i).d) (fun i => (f i).xs)
  let r := emitted Z.hk Z.b₀ l (fun i => (f i).y) (fun i => (f i).d) (fun i => (f i).ys)
  have left : Write (S.grow H) l (fun i => 3*(f i).xs.length) :=
    g.left.write Z.hk Z.a₀ (Extends.self (fun i => (room i).top.2.2.2.2.2.2.1))
      g.count g.low g.width g.x (fun i => (room i).src)
      (fun i => by have := (room i).top;change _ ≤ H i;omega)
  have low (i : I) (j : Nat) (h : j < S.h i ∨ (f i).base ≤ j) : l i j = S.data i j := by
    have := (room i).top
    have := (room i).src
    exact ite_eq_right (by dsimp only;omega)
  let ctx : Extends S ((S.grow H).update l) id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => (room i).top.2.2.2.2.2.2.1,
      fun i j hj => low i j (.inl hj)⟩
  have right : Write ((S.grow H).update l) r (fun i => 3*(f i).ys.length) :=
    g.right.write Z.hk Z.b₀ ctx g.count g.low g.width g.y (fun i => (room i).top.2.2.1)
      (fun i => by have := (room i).top;change _ ≤ H i;omega)
  obtain ⟨X,hx,fx⟩ := g.left.width Z.hk Z.a₀ g.count g.low g.width
  obtain ⟨Y,hy,fy⟩ := g.right.width Z.hk Z.b₀ g.count g.low g.width
  refine ⟨r,fun i => X i+Y i,(left.seq right).reprice (.const _ 3)
    (fun i => by unfold Task.D;omega),?_,hx.add hy,?_⟩
  · intro i j hj
    have := (room i).top
    exact (ite_eq_right (by dsimp only;omega)).trans (low i j hj)
  · intro i
    obtain ⟨a,b,_,start,lo,hi,_⟩ := (room i).top
    refine ⟨start,(room i).last_lt,⟨a,lo,?_,sound_mono (fx i) (Nat.le_add_right ..)⟩,
      ⟨b,hi,region_stream ..,sound_mono (fy i) (Nat.le_add_left ..)⟩,g.l i,g.r i⟩
    have x : HistK.Stream (l i) (f i).x (points Z.hk Z.a₀ (f i).d (f i).xs) := region_stream ..
    apply HistK.stream_congr x
    intro j _ hj
    rw [points_length] at hj
    have := (room i).gap
    exact ite_eq_right (by dsimp only;omega)

end MSSC.Edition2.Sparse
