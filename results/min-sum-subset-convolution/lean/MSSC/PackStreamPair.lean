import MSSC.PackStreamFill

/-! Generate both streams from the same immutable prefix. The
generated lists can have unrelated lengths, including zero. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {I : Type} {S : Scope I} {a b c K J digit : Nat}
    {Z : CyclicBank.Plan a b c K J digit} {f : I → Task a b} {H : I → Nat}

structure Supply (S : Scope I) (f : I → Task a b) : Prop where
  left : Generator S (fun i => (f i).m) (fun i => (f i).xs)
  right : Generator S (fun i => (f i).m) (fun i => (f i).ys)
  count : Reads S (fun i => (f i).m)
  low : Reads S (fun i => (f i).d)
  high : Reads S (fun i => (f i).e)
  x : Reads S (fun i => (f i).x)
  y : Reads S (fun i => (f i).y)
  base : Reads S (fun i => (f i).base)
  small : Poly S.n (fun i => depth (f i))
  l : ∀ i, Suffix.Layer (f i).xs (f i).d (f i).A
  r : ∀ i, Suffix.Layer (f i).ys (f i).d (f i).B

structure Room (Z : CyclicBank.Plan a b c K J digit) (p : Task a b) (lo hi : Nat) : Prop where
  reg : 80 ≤ lo
  src : lo ≤ p.x
  gap : p.x+3*p.xs.length ≤ p.y
  free : p.y+3*p.ys.length+7 ≤ p.base
  endAt : p.base+footprint digit J K p < hi

theorem Room.last_lt {p : Task a b} {lo hi : Nat} (t : Room Z p lo hi) :
    last Z p < hi := Nat.lt_of_le_of_lt (space_le ..) t.endAt

theorem Room.top {p : Task a b} {lo hi : Nat} (t : Room Z p lo hi) :
    80 ≤ p.x ∧ 80 ≤ p.y ∧ lo ≤ p.y ∧ 87 ≤ p.base ∧
    p.x+3*p.xs.length ≤ p.base-7 ∧ p.y+3*p.ys.length ≤ p.base-7 ∧
    lo ≤ hi ∧ p.base < hi := by
  obtain ⟨a,b,c,d,e⟩ := t
  omega

theorem Supply.dim (g : Supply S f) : Poly S.n (fun i => (f i).E) :=
  g.small.le fun _ => by unfold depth;omega

theorem Supply.width (g : Supply S f) : Poly S.n (fun i => (f i).d) :=
  g.dim.le fun _ => Nat.le_add_right ..

theorem Supply.input (g : Supply S f) : Input S f :=
  ⟨g.left.count,g.right.count,g.x,g.y,g.count,
    ((Reads.const _ 2).power (g.low.add g.high) g.dim).congr
      fun i => (f i).volume.symm,g.base⟩

theorem Input.extend (h : Input S f) {D : Scope I} (e : Extends S D id) : Input D f :=
  ⟨h.xs.grow e,h.ys.grow e,h.x.grow e,h.y.grow e,h.m.grow e,h.V.grow e,h.base.grow e⟩

theorem sound_mono {p n u v : Nat} {xs : List (HistK.Point p n)} (h : HistK.Sound u u xs)
    (le : u ≤ v) : HistK.Sound v v xs :=
  let e := Nat.pow_le_pow_right (by decide : 0 < 2) le
  ⟨Nat.le_trans h.1 e,fun i hi => Nat.le_trans (h.2.1 i hi) e,
    fun i hi => Nat.le_trans (h.2.2 i hi) e⟩

end MSSC.Edition2.Sparse
