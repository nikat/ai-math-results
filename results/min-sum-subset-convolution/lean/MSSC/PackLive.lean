import MSSC.PackExecute
import MSSC.AxisBounds

/-! Read-only access to the true prefix arrays and minimum tape.
The invariant also applies inside a pass that updates other arrays. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I J : Type} {S : Scope I} {g : Nat} {q : I → Tape g}

structure Live (S : Scope I) (q : I → Tape g) : Prop where
  size : ∀ x, S.n x = (q x).size
  dimReg : ∃ i, ∀ x, S.arg x i = ↑(q x).n
  bitReg : ∃ i, ∀ x, S.arg x i = ↑(q x).β
  offReg : ∃ i, ∀ x, S.arg x i = ↑(q x).off
  room : ∀ x, 132*2^(q x).n ≤ (q x).off+S.h x
  rows : ∀ x (i : Index (q x).n), let p := q x
    S.data x (recordAddr p.n i.val-p.off) = AxisK.minima p.n p.m i
  left : ∀ x (i : Index (q x).n), let p := q x
    S.data x (Scale.start p.n+i.val-p.off) = Scale.word p.β p.k p.left i
  right : ∀ x (i : Index (q x).n), let p := q x
    S.data x (Scale.start p.n+2^p.n+i.val-p.off) = Scale.word p.β p.k p.right i

theorem Live.pre (h : Live S q) (f : J → I) :
    Live (S.pre f) (fun y => q (f y)) :=
  ⟨fun y => h.size (f y),h.dimReg.imp (fun _ e y => e (f y)),
    h.bitReg.imp (fun _ e y => e (f y)),h.offReg.imp (fun _ e y => e (f y)),
    fun y => h.room (f y),fun y => h.rows (f y),fun y => h.left (f y),fun y => h.right (f y)⟩

theorem Live.bind (h : Live S q) (v : I → Int) : Live (S.bind v) q :=
  ⟨h.size,h.dimReg.elim (fun i e => ⟨some i,e⟩),
    h.bitReg.elim (fun i e => ⟨some i,e⟩),h.offReg.elim (fun i e => ⟨some i,e⟩),
    h.room,h.rows,h.left,h.right⟩

theorem short_poly {n k : I → Nat} (a : Poly n k) : Short n (fun x => k x) :=
  short_of_power a fun _ => Nat.le_of_lt Nat.lt_two_pow_self

theorem Tape.live {H : Tape g → Nat} (high : ∀ x : Tape g, 132*2^x.n ≤ x.off+H x) :
    Live (scope g H) id := by
  refine ⟨fun _ => rfl,⟨(0 : Fin 11),fun x => x.ready.arrays.size⟩,⟨(1 : Fin 11),fun x => x.ready.arrays.bits⟩,
    ⟨(10 : Fin 11),fun _ => rfl⟩,high,?_,?_,?_⟩
  · intro x i
    have low : x.off ≤ recordAddr x.n i.val := by
      have := x.small
      unfold recordAddr
      omega
    change x.m (x.off+(recordAddr x.n i.val-x.off)) = x.m _
    rw [Nat.add_sub_of_le low]
    rfl
  · intro x i
    have low : x.off ≤ Scale.start x.n+i.val := by
      have := x.small
      unfold Scale.start Pack.base
      omega
    change x.m (x.off+(Scale.start x.n+i.val-x.off)) = _
    rw [Nat.add_sub_of_le low,x.ready.lword]
    rfl
  · intro x i
    have low : x.off ≤ Scale.start x.n+2^x.n+i.val := by
      have := x.small
      unfold Scale.start Pack.base
      omega
    change x.m (x.off+(Scale.start x.n+2^x.n+i.val-x.off)) = _
    rw [Nat.add_sub_of_le low,x.ready.rword]
    rfl

end MSSC.Edition2
