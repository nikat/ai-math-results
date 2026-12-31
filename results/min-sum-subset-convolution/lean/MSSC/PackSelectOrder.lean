import MSSC.PackGroupRead

/-! One counter suffices to generate the complete family. The program
evaluates its bound and reads any position of the requested order. -/
namespace MSSC.Edition2.Rows
open Covering

theorem pair_lt {x u y v : Nat} (a : x < u) (b : y < v) : x*v+y < u*v := by
  have h := Nat.mul_le_mul_right v (show x+1 ≤ u from a)
  rw [Nat.succ_mul] at h
  omega

theorem pair_div {x y v : Nat} (b : y < v) : (x*v+y)/v = x := by
  rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt b,Nat.add_zero]

theorem pair_mod {x y v : Nat} (b : y < v) : (x*v+y)%v = y := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]

namespace Deck
variable (d : Deck)

def select (i : Nat) :=
  let m := d.menu.length^d.s
  let j := i/3^d.E
  d.order (j/m/2^d.q) (j/m%2^d.q) (j%m) (i%3^d.E)

theorem select_valid (i : Nat) : (List.range d.n).Perm (d.select i) :=
  d.valid ..

theorem select_covers (v : Word) (hit : v.Perm (d.t.all d.H)) :
    ∃ i < d.count, Arranged (d.t.shape d.H) (readOrder (d.select i) v) := by
  obtain ⟨p,hp,ok⟩ := d.family.covers v hit
  obtain ⟨x,hx,z,hz,y,hy,w,hw,rfl⟩ := d.member.mp hp
  refine ⟨_,pair_lt (pair_lt (pair_lt hx hz) hy) hw,?_⟩
  simp only [select,pair_div hw,pair_mod hw,pair_div hy,pair_mod hy,pair_div hz,pair_mod hz]
  exact ok

end Deck

theorem DeckRead.select {I : Type} {S : Scope I} {d : I → Deck} (r : DeckRead S d)
    {i : I → Nat} (counter : Reads S i) :
    VectorRead S (fun x => (d x).select (i x)) :=
  let m := (r.menu.select List.length).power r.s r.s_small
  let b := (Reads.const _ 3).power r.E r.E_small
  let q := (Reads.const _ 2).power r.q r.small
  let j := counter.div b
  r.order ((j.div m).div q) ((j.div m).mod q) (j.mod m) (counter.mod b)

structure Generated {I : Type} (S : Scope I) (t : I → Task) (H : Word)
    (K R : Nat) (count : I → Nat) (order : I → Nat → List Nat) : Prop where
  length : Reads S count
  entry : ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p →
    ∀ {j : J → Nat}, Reads D j → VectorRead D (fun y => order (p y) (j y))
  valid : ∀ x i, (List.range ((t x).size H)).Perm (order x i)
  hit : ∀ x v, v.Perm ((t x).all H) →
    ∃ i < count x, Arranged ((t x).shape H) (readOrder (order x i) v)
  price : ∀ x, count x * (t x).fee H ≤
    ((t x).size H^R * 2^((t x).size H/K)) * classCount ((t x).all H)

theorem generate {I : Type} {S : Scope I} {t : I → Task} (r : TaskRead S t)
    (H : Word) (letter : 0 < H.length) (K : Nat) (pos : 0 < K)
    (big : ∀ i, height (scale K H) ^ 2 ≤ (t i).size H) :
    ∃ count order, Generated S t H K (height (scale K H)) count order := by
  let L := scale K H
  have u : 2 ≤ L := by unfold L scale; omega
  let d := fun i => deck (t i) H L u (big i)
  have a : DeckRead S d := deck_readable r (.const S H) (fun _ => letter) L u big
  exact ⟨fun i => (d i).count,fun i => (d i).select,a.count,
    fun v _ c => (a.view v).select c,fun i j => (d i).select_valid j,
    fun i => (d i).select_covers,fun i => by
      have le := order_bound (t i) H K pos (big i)
      change (d i).family.orders.length * (t i).fee H ≤ _ at le
      rw [Deck.family_length] at le
      exact le⟩

end MSSC.Edition2.Rows
