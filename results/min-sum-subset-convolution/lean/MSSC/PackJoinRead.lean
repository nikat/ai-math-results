import MSSC.PackJoinExact

/-! Direct RAM enumeration, with no search through an exponential
number of invalid assignments. -/
namespace MSSC.Edition2.Masks.Join.Slice
open Combinations Covering.Quota

variable {A B : Type} {S : Scope A} {T : Scope B} {q : B → A}

structure Input (S : Scope A) (p : A → Slice) : Prop where
  n : Reads S (fun x => (p x).n)
  i : Reads S (fun x => (p x).i)
  j : Reads S (fun x => (p x).j)
  l : Reads S (fun x => (p x).l)
  d : Reads S (fun x => (p x).d)
  k : Reads S (fun x => (p x).k)
  N : Poly S.n (fun x => (p x).n)
  D : ∀ x, (p x).d < 2^(p x).n
  K : ∀ x, (p x).k < 2^(p x).n

namespace Input
variable {p : A → Slice} {a c : A → Nat} (w : Input S p)
include w

theorem view (ctx : View S T q) : Input T (fun y => p (q y)) :=
  ⟨w.n.view ctx,w.i.view ctx,w.j.view ctx,w.l.view ctx,w.d.view ctx,w.k.view ctx,
   w.N.view ctx,fun _ => w.D _,fun _ => w.K _⟩

theorem common : Reads S (fun x => (p x).H) := w.d.and w.k w.n w.N w.K
theorem fixed : Reads S (fun x => Join.fixed (p x).n (p x).d (p x).k) :=
  (w.d.flip w.n w.N w.D).and w.k w.n w.N w.K

theorem vacant : Reads S (fun x => Join.vacant (p x).n (p x).d (p x).k) :=
  (w.d.flip w.n w.N w.D).and (w.k.flip w.n w.N w.K) w.n w.N
    (fun x => Suffix.flip_lt (w.K x))

theorem mobile : Reads S (fun x => Join.mobile (p x).n (p x).d (p x).k) :=
  w.d.and (w.k.flip w.n w.N w.K) w.n w.N (fun x => Suffix.flip_lt (w.K x))

theorem h : Reads S (fun x => (p x).h) := w.common.ones w.n w.N
theorem b : Reads S (fun x => (p x).b) := w.fixed.ones w.n w.N
theorem r : Reads S (fun x => (p x).r) := w.vacant.ones w.n w.N
theorem s : Reads S (fun x => (p x).s) := w.mobile.ones w.n w.N
theorem u : Reads S (fun x => (p x).u) := w.i.sub w.h
theorem v : Reads S (fun x => (p x).v) := w.j.sub w.b

theorem left : Reads S (fun x => (p x).left) :=
  (w.h.add w.u).ite_eq w.i ((w.h.add (w.r.sub w.u)).ite_eq w.l
    (read_ways w.r w.u (w.N.le fun _ => ones_le ..)) (.const _ 0)) (.const _ 0)

theorem right : Reads S (fun x => (p x).right) :=
  (w.b.add w.v).ite_eq w.j (read_ways w.s w.v (w.N.le fun _ => ones_le ..)) (.const _ 0)

theorem X (idx : Reads S a) (ha : ∀ x, a x < (p x).left) :
    Reads S (fun x => (p x).X (a x)) :=
  read_pick w.n w.vacant w.u idx w.N (fun x => (quotasL (ha x)).2.2)

theorem Y (idx : Reads S c) (hc : ∀ x, c x < (p x).right) :
    Reads S (fun x => (p x).Y (c x)) :=
  read_pick w.n w.mobile w.v idx w.N (fun x => (quotasR (hc x)).2)

theorem E (idx : Reads S a) (ha : ∀ x, a x < (p x).left) :
    Reads S (fun x => (p x).E (a x)) :=
  w.common.xor (w.X idx ha) w.n w.N (fun x => common_lt (w.K x) _) (fun x => (validX (ha x)).1)

theorem O (idx : Reads S a) (ha : ∀ x, a x < (p x).left) :
    Reads S (fun x => (p x).O (a x)) :=
  w.common.xor (w.vacant.xor (w.X idx ha) w.n w.N
    (fun x => vacant_lt (w.K x) _) (fun x => (validX (ha x)).1)) w.n w.N
    (fun x => common_lt (w.K x) _)
    (fun x => Nat.xor_lt_two_pow (vacant_lt (w.K x) _) (validX (ha x)).1)

theorem J (idx : Reads S c) (hc : ∀ x, c x < (p x).right) :
    Reads S (fun x => (p x).J (c x)) :=
  w.fixed.xor (w.Y idx hc) w.n w.N (fun x => fixed_lt (w.K x) _) (fun x => (validY (hc x)).1)

theorem I (aidx : Reads S a) (cidx : Reads S c)
    (ha : ∀ x, a x < (p x).left) (hc : ∀ x, c x < (p x).right) :
    Reads S (fun x => (p x).I (a x) (c x)) :=
  ((w.O aidx ha).xor (w.J cidx hc) w.n w.N (fun x => (validL (w.K x) (ha x)).2.1)
    (fun x => (validR (w.K x) (hc x)).1)).flip w.n w.N
    (fun x => Nat.xor_lt_two_pow (validL (w.K x) (ha x)).2.1 (validR (w.K x) (hc x)).1)

theorem delta (cidx : Reads S c) (hc : ∀ x, c x < (p x).right) :
    Reads S (fun x => (p x).D (c x)) :=
  w.d.and ((w.J cidx hc).flip w.n w.N (fun x => (validR (w.K x) (hc x)).1))
    w.n w.N (fun x => Suffix.flip_lt (validR (w.K x) (hc x)).1)

end Input
end MSSC.Edition2.Masks.Join.Slice
