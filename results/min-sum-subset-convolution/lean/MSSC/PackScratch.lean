import MSSC.PackAccess

/-! A scalar computation with temporary memory. It may reuse all
cells between the source and its declared limit. Its result is in
the first such cell. Outside this interval the frame is exact. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J U : Type} {S : Scope I} {D : Scope J} {E : Scope U}
    {q : J → I} {u : U → J} {H T : I → Nat} {v : I → Int}

structure Borrow (S : Scope I) (D : Scope J) (q : J → I) extends Extends S D q where
  same : ∀ i, D.h i = S.h (q i)

def Borrow.self (S : Scope I) : Borrow S S id :=
  ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,fun _ _ _ => rfl⟩,fun _ => rfl⟩

def View.borrow (ctx : View S D q) : Borrow S D q := ⟨ctx.extendsTo,ctx.high⟩

def Borrow.trans (a : Borrow S D q) (b : Borrow D E u) : Borrow S E (fun i => q (u i)) :=
  ⟨a.toExtends.trans b.toExtends,fun i => (b.same i).trans (a.same _)⟩

def Borrow.pick (h : Borrow S D q) (k : I → Nat) :
    Borrow (S.pick k) (D.pick (fun i => k (q i))) (fun i => ⟨q i.1,i.2⟩) :=
  ⟨⟨Option.map h.var,by intro i t;cases t with
    | none => rfl
    | some t => exact h.arg _ _,fun i => h.size i.1,fun i => h.high i.1,
      fun i j hi => h.data i.1 j hi⟩,fun i => h.same i.1⟩

def Borrow.bind (h : Borrow S D q) (v : I → Int) :
    Borrow (S.bind v) (D.bind (fun i => v (q i))) q :=
  ⟨⟨Option.map h.var,by intro i t;cases t with
    | none => rfl
    | some t => exact h.arg _ _,h.size,h.high,h.data⟩,h.same⟩

theorem Write.view {out : I → Mem} (h : Write S out T) (ctx : View S D q) :
    Write D (fun i => out (q i)) (fun i => T (q i)) := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨fun j => P.get (ctx.var j),P.r,fun _ => P.low _⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  refine ⟨c,fun i => F (q i),small.view ctx,?_⟩
  intro i m hm
  rw [ctx.high]
  exact ev (q i) m ⟨fun j => (hm.regs _).trans (ctx.arg _ j),
    fun j => (hm.heap j).trans (congrFun (ctx.data i) j)⟩

structure Scratch (S : Scope I) (H : I → Nat) (v : I → Int) (T : I → Nat) : Prop where
  small : Short S.n v
  room : ∀ i, S.h i < H i
  run : ∀ {J : Type} {D : Scope J} {q : J → I}, Borrow S D q →
    ∃ out, Write (D.grow (fun i => H (q i))) out (fun i => T (q i)) ∧
      (∀ i j, j < D.h i ∨ H (q i) ≤ j → out i j = D.data i j) ∧
      (∀ i, out i (D.h i) = v (q i))

theorem Scratch.borrow (h : Scratch S H v T) (ctx : Borrow S D q) :
    Scratch D (fun i => H (q i)) (fun i => v (q i)) (fun i => T (q i)) := by
  refine ⟨?_,fun i => by rw [ctx.same];exact h.room _,fun less => h.run (ctx.trans less)⟩
  obtain ⟨d,p⟩ := h.small
  exact ⟨d,fun i => by rw [ctx.size];exact p _⟩

theorem Scratch.view (h : Scratch S H v T) (ctx : View S D q) :
    Scratch D (fun i => H (q i)) (fun i => v (q i)) (fun i => T (q i)) := h.borrow ctx.borrow

end MSSC.Edition2
