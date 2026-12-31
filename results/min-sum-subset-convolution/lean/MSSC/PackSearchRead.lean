import MSSC.PackSearchReadRows
import MSSC.PackSearchAxes

/-! The indexed correction rectangle remains accessible when a
matching dictionary or another temporary array is added to the heap. -/
namespace MSSC.Edition2.Dense.SearchKey
open Block

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I} {v : I → Pattern p}

theorem read_rectangle (cap : p.L.need+p.L.q ≤ m) (h : Pattern.Input S v)
    (second : Reads S (fun i => (v i).z.j))
    (j : ∀ i, Fin (count (v i))) (idx : Reads S (fun i => (j i).val)) :
    Rectangle.Input S (v:=v) (fun i => (get (j i)).rectangle cap) := by
  have key := read_key h second j idx
  refine ⟨h,second,key.address,key.left,key.right,?_⟩
  intro U D q ctx x y a b
  have inside := read_key (h.grow ctx) (second.grow ctx) (fun i => j (q i)) (idx.grow ctx)
  exact inside.point cap x y a b

end MSSC.Edition2.Dense.SearchKey
