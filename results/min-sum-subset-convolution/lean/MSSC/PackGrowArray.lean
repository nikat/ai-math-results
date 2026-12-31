import MSSC.PackGrow
import MSSC.PackArray

/-! Produce an array of any length above the source area. Previously
emitted records and other scratch data above the source do not
affect the expression programs for later records. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S D : Scope I} {base k : I → Nat}

def Extends.loop (e : Extends S D id) {d : I → Nat → Mem}
    (same : ∀ x u j, j < S.h x → d x u j = D.data x j) :
    Extends (S.pick k) (D.within k d) id where
  var := Option.map e.var
  arg x a := by cases a with | none => rfl | some a => exact e.arg x.1 a
  size x := e.size x.1
  high x := e.high x.1
  data x j lt := (same x.1 x.2 j lt).trans (e.data x.1 j lt)

theorem Write.generate {f : I → Nat → Int}
    (e : Extends S D id) (addr : Reads S base) (count : Reads S k)
    (source : ∀ x, S.h x ≤ base x) (room : ∀ x, base x+k x ≤ D.h x)
    (value : Read (S.pick k) (fun i => f i.1 i.2.val)) :
    Write D (fun x => region (D.data x) (base x) (k x) (f x)) k := by
  have c := e.loop (k:=k) (d:=block D base f) (fun x u j lt => by
    have := source x
    exact ite_eq_right (by omega))
  exact Write.fill (f:=f) (base:=base) (k:=k) (count.grow e)
    ((addr.view (View.pick S k)).grow c) (value.grow c) room

end MSSC.Edition2
