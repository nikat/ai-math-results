import MSSC.PackTaskRead

/-! With the height fixed, the common core and its greedy table range
over a finite set independent of the input length. -/
namespace MSSC.Edition2.Rows
open Covering
variable {I J : Type} {S : Scope I} {V : Scope J} {p : J → I}
    {t : I → Task} {H : I → Word} {d : I → Deck}

structure DeckRead (S : Scope I) (d : I → Deck) : Prop where
  task : TaskRead S (fun i => (d i).t)
  letter : FiniteRead S (fun i => (d i).H)
  pos : ∀ i, 0 < (d i).H.length
  height : FiniteRead S (fun i => (d i).R)
  q : Reads S (fun i => (d i).q)
  small : Poly S.n (fun i => (d i).q)
  dev : Reads S (fun i => (d i).D)

theorem deck_readable (r : TaskRead S t) (h : FiniteRead S H) (pos : ∀ i, 0 < (H i).length)
    (L : Nat) (u : 2 ≤ L) (big : ∀ i, height L ^ 2 ≤ (t i).size (H i)) :
    DeckRead S (fun i => deck (t i) (H i) L u (big i)) :=
  ⟨r,h,pos,.const _ _,(r.size h.vector).div (.const _ _),
    (r.poly h.vector).le (fun _ => Nat.div_le_self ..),.const _ _⟩

namespace DeckRead
variable (r : DeckRead S d)
include r

theorem view (h : View S V p) : DeckRead V (fun i => d (p i)) :=
  ⟨r.task.view h,r.letter.view h,fun _ => r.pos _,r.height.view h,r.q.view h,r.small.view h,r.dev.view h⟩

theorem n : Reads S (fun i => (d i).n) := r.task.size r.letter.vector

theorem n_small : Poly S.n (fun i => (d i).n) := r.task.poly r.letter.vector

theorem R : Reads S (fun i => (d i).R) := r.height.select id

theorem s : Reads S (fun i => (d i).s) :=
  r.q.sub (((r.R).mul r.q).div (r.dev.power (.const _ 2) (.const _ 2)))

theorem s_small : Poly S.n (fun i => (d i).s) := r.small.le (fun _ => Deck.kept _)

theorem trim {v : I → Nat} (a : Reads S v) :
    Reads S (fun i => Rows.trim (d i).q (d i).D (v i)) :=
  (a.div r.q).sub (r.dev.add (.const _ 1))

theorem bounded_trim {v : I → Word} (a : VectorRead S v)
    (bound : ∀ i, (trimWord (d i).q (d i).D (v i)).length ≤ (d i).R) :
    FiniteRead S (fun i => trimWord (d i).q (d i).D (v i)) := by
  obtain ⟨m,small⟩ := r.height.bound
  have key (c : Tint) :
      FiniteRead S (fun i => Rows.trim (d i).q (d i).D ((v i).count c)) := by
    apply (r.trim (count_readable a c)).finite (m:=m)
    intro i
    have b := Nat.le_trans (List.count_le_length (a:=c)) (Nat.le_trans (bound i) (small i))
    rw [trimWord,spell_count] at b
    exact b
  exact ((key 0).combine (key 1) (fun x y =>
    List.replicate x 0 ++ List.replicate y 1 : Nat → Nat → Word)).combine (key 2)
      (fun x z => x ++ List.replicate z 2)

theorem core : FiniteRead S (fun i => (d i).core) := by
  obtain ⟨m,b⟩ := r.height.bound
  have cap (i : I) := (d i).good_size
  simp only [Task.sizes] at cap
  have g := r.bounded_trim r.task.g (fun i => show (d i).core.g.length ≤ _ by have := cap i; omega)
  have y := r.bounded_trim r.task.y (fun i => show (d i).core.y.length ≤ _ by have := cap i; omega)
  have z := r.bounded_trim r.task.z (fun i => show (d i).core.z.length ≤ _ by have := cap i; omega)
  have k : FiniteRead S (fun i => (d i).core.b) := by
    apply (r.trim r.task.b).finite (m:=m)
    intro i
    apply Nat.le_trans _ (b i)
    apply Nat.le_trans (Nat.le_mul_of_pos_right (d i).core.b (r.pos i))
    have := cap i
    omega
  exact (((g.combine y Prod.mk).combine z Prod.mk).combine k
    (fun q j => Task.mk q.1.1 q.1.2 q.2 j))

theorem D0 : FiniteRead S (fun i => (d i).D0) :=
  r.height.combine (r.core.combine r.letter Task.size) Nat.sub

theorem menu : FiniteRead S (fun i => (d i).menu) :=
  (r.core.combine r.letter Task.shape).combine r.D0 table

theorem used : TaskRead S (fun i => (d i).used) :=
  (TaskRead.fixed r.core).copies r.s r.s_small

theorem extra : TaskRead S (fun i => (d i).extra) := r.task.rest r.used

theorem E : Reads S (fun i => (d i).E) :=
  r.n.sub (r.s.mul (r.core.combine r.letter Task.size |>.select id))

theorem E_small : Poly S.n (fun i => (d i).E) := r.n_small.le fun _ => Nat.sub_le ..

end DeckRead
end MSSC.Edition2.Rows
