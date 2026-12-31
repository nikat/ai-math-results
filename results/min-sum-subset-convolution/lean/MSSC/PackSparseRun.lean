import MSSC.PackStreamReady

/-! The generator and tensor command are composed without any
uninitialized memory assumption. Low logical registers are reset
after every call to restore the ordinary read interface. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {I : Type} {S : Scope I} {a b c K J digit : Nat}
    {Z : CyclicBank.Plan a b c K J digit} {f : I → Task a b} {H : I → Nat}

def clear (m : Mem) := region m 0 80 (fun _ => 0)

theorem clear_low (m : Mem) {j : Nat} (low : j < 80) : clear m j = 0 :=
  ite_eq_left ⟨Nat.zero_le _,low⟩

theorem clear_high (m : Mem) {j : Nat} (hi : 80 ≤ j) : clear m j = m j :=
  ite_eq_right (by omega)

theorem erase (S : Scope I) (space : ∀ i, 80 ≤ S.h i) :
    Write S (fun i => clear (S.data i)) (fun _ => 0) :=
  (Write.fill (S:=S) (base:=fun _ => 0) (f:=fun _ _ => 0) (.const _ 80)
    (.const _ 0) (.literal _ 0) space).reprice (.const _ 80) fun _ => Nat.le_refl _

structure Result (Z : CyclicBank.Plan a b c K J digit) (p : Task a b) (lo : Nat)
    (mem out : Mem) : Prop where
  low : ∀ j, j < 80 → out j = 0
  frame : ∀ j, 80 ≤ j → j < lo ∨ last Z p ≤ j → out j = mem j
  answers : ∀ (z : Word c p.m) (s : Nat), s < 2^p.d → ones p.d s = p.A+p.B → ∀ w,
    out (address Z p z s w) = Suffix.answer p.Q Z.T p.xs p.ys p.d z s w

theorem Supply.run (g : Supply S f) (room : ∀ i, Room Z (f i) (S.h i) (H i))
    (heap : Poly S.n (fun i => (H i).log2)) :
    ∃ out, Write (S.grow H) out (fun i => time digit J (f i)) ∧
      ∀ i, Result Z (f i) (S.h i) (S.data i) (out i) := by
  obtain ⟨d,B,w,fr,small,ready⟩ := g.prepare room
  obtain ⟨ctx⟩ := fr.extend room
  obtain ⟨out,work,done⟩ := CyclicBank.program Z (Input.extend g.input ctx) ready g.small small heap
  have go := (w.mono (U:=fun i => time digit J (f i)) fun _ => Nat.le_add_left ..).comp work
  have h := erase ((S.grow H).update out) (fun i => (ready i).high)
  refine ⟨fun i => clear (out i),go.comp (h.mono fun _ => Nat.zero_le _),?_⟩
  intro i
  have top := (room i).top
  have src := (room i).src
  have bound : (f i).base ≤ last Z (f i) := (ready i).last_base
  refine ⟨fun _ hj => clear_low _ hj,?_,?_⟩
  · intro j hj keep
    exact (clear_high (out i) hj).trans (((done i).frame j hj (by omega)).trans (fr i j (by omega)))
  · intro z s hs hw w
    have a := (address_bounds (Z:=Z) (p:=f i) z s w).1
    unfold row CollectK.bank RingK.origin at a
    exact (clear_high (out i) (j:=address Z (f i) z s w) (by omega)).trans
      ((done i).answers z s hs hw w)

def Result.extendsTo {out : I → Mem} (h : ∀ i, Result Z (f i) (S.h i) (S.data i) (out i))
    (room : ∀ i, Room Z (f i) (S.h i) (H i))
    (init : ∀ i j, j < 80 → S.data i j = 0) :
    Extends S ((S.grow H).update out) id :=
  ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => (room i).top.2.2.2.2.2.2.1,fun i j hj =>
    if low : j < 80 then ((h i).low j low).trans (init i j low).symm
    else (h i).frame j (Nat.le_of_not_gt low) (.inl hj)⟩

end MSSC.Edition2.Sparse
