import MSSC.PackMatchingFeed

/-! Sort once, then stream all intervals into one disjoint
destination. The right dictionary is the only working array. -/
namespace MSSC.Edition2.Sort.Matching
open Dense RAM RAM.Flow

variable {I : Type} {S : Scope I} {w : I → Matching} {emit : Bool} {dest L : I → Nat}

theorem Input.program (h : Input S w) (base : Reads S S.h)
    (room : ∀ i, S.h i + 2*(w i).b.n+1 ≤ dest i)
    (fits : ∀ i, (w i).Bounded emit (L i)) :
    Increment S dest L (fun i => (w i).price emit) (fun i => (w i).answer emit) := by
  let top := fun i => S.h i+2*(w i).b.n+1
  have addr : Reads S top := (base.add ((Reads.const _ 2).mul h.right.n)).add (.const _ 1)
  apply Increment.prepare (T:=fun i => (w i).b.n)
    (U:=fun i => fee (w i).left fun x => ((w i).stream emit x).length)
    addr (fun i => by unfold top;omega) room
  intro J F y ctx
  have st : Reads F F.h := (base.grow ctx.toExtends).congr fun i => (ctx.same i).symm
  have ht (i : J) : F.h i + 2*(w (y i)).b.n+1 = top (y i) := by rw [ctx.same]
  obtain ⟨mid,cmd,stay,lookup⟩ := (h.right.borrow ctx).build (H:=fun i => top (y i))
    st (fun i => Nat.le_of_eq (ht i))
  simp only [ht] at stay
  refine ⟨mid,cmd,stay,?_⟩
  let D := (F.grow (fun i => top (y i))).update mid
  have ext : Extends F D id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => by
      change F.h i ≤ top (y i)
      rw [← ht]; omega,fun i j hj => stay _ _ (.inl hj)⟩
  have src := ctx.toExtends.trans ext
  let left := fun i => (w (y i)).left
  have count : Reads D left := h.left.grow src
  have pick := View.pick D left
  have outer := src.trans pick.extendsTo
  let x : ∀ i : Cursor left, Fin (w (y i.1)).left := Sigma.snd
  have ask := h.ask.useCursor (q:=fun i : Cursor left => y i.1) (k:=fun i => (w i).left) (j:=x) outer count.index
  have records := lookup pick ask
  have entries := h.feed (q:=fun i : Cursor left => y i.1) (x:=x) outer count.index records emit
  have le (i : J) : D.h i ≤ dest (y i) := room _
  have step := Increment.stream (S:=D.pick left) (L:=fun i => L (y i.1)) (dest:=fun i => dest (y i.1))
    entries (fun i => le i.1) (fun i => (fits (y i.1)).fits (x i))
  have body := Increment.loop (L:=fun i => L (y i)) count step le
  apply body.congr
  exact fun i j => (w (y i)).run emit j

end MSSC.Edition2.Sort.Matching
