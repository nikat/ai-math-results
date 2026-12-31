import MSSC.GridFill
import MSSC.GridRead

/-! Grid headers occupy five cells. The static offset lists are
referenced by address and can be shared between headers. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

structure Grid (p n : Nat) where
  a : Nat
  b : Nat
  z : Nat
  xs : List (Nat × Nat)
  ys : List (Nat × Nat)
  entry : Nat × Nat → Nat × Nat → Point p n

variable {sp len : Nat} {G : Grid p n} {F : Grid q n}

def Grid.header (G : Grid p n) := [G.a,G.xs.length,G.b,G.ys.length,G.z]
def Grid.items (G : Grid p n) := points G.entry G.xs G.ys
def Grid.stop (G : Grid p n) := G.z+3*(G.xs.length*G.ys.length)
def Grid.work (G : Grid p n) := 16*(G.xs.length*G.ys.length)+10*G.xs.length+13
def Grid.reads (G : Grid p n) (j : Nat) :=
  G.a ≤ j ∧ j < G.a+2*G.xs.length ∨ G.b ≤ j ∧ j < G.b+2*G.ys.length ∨
  ∃ e ∈ G.xs, ∃ f ∈ G.ys, j = e.2+f.2

theorem Grid.size (G : Grid p n) : G.items.length = G.xs.length*G.ys.length := points_length

structure Image (H W L w y : Nat) (m : Mem) (G : Grid p n) : Prop where
  la : 80 ≤ G.a
  lb : 80 ≤ G.b
  sa : G.a+2*G.xs.length ≤ y
  sb : G.b+2*G.ys.length ≤ y
  out : y ≤ G.z
  far : Addr H W G.stop
  left : QuotaK.Tape m G.a (pairs G.xs)
  right : QuotaK.Tape m G.b (pairs G.ys)
  fit : ∀ e ∈ G.xs, Data W (e.1 : Int) ∧ Data W (e.2 : Int)
  valid : ∀ e ∈ G.xs, ∀ f ∈ G.ys, Valid W y m G.entry e f
  sound : Sound L w G.items

theorem Image.change (im : Image H W L w y m G)
    (same : ∀ i, G.reads i → t i = m i) : Image H W L w y t G := by
  refine { im with
    left := QuotaK.tape_congr im.left ?_
    right := QuotaK.tape_congr im.right ?_
    valid := ?_ }
  · intro j lo hi
    rw [pairs_length] at hi
    exact same _ (.inl ⟨lo,hi⟩)
  · intro j lo hi
    rw [pairs_length] at hi
    exact same _ (.inr (.inl ⟨lo,hi⟩))
  · intro e he f hf
    have rd := im.valid e he f hf
    exact { rd with val := (same _ (.inr (.inr ⟨e,he,f,hf,rfl⟩))).trans rd.val }

theorem Image.range (im : Image H W L w y m G) {i : Nat} (hi : G.reads i) :
    80 ≤ i ∧ i < y := by
  rcases hi with h|h|⟨e,he,f,hf,rfl⟩
  · have := im.la; have := im.sa; omega
  · have := im.lb; have := im.sb; omega
  · have v := im.valid _ he _ hf
    exact ⟨v.lo,v.hi⟩

end MSSC.RAM.Flow.GridK
