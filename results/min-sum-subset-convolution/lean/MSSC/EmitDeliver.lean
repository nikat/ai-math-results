import MSSC.EmitSort

/-! Pack, radix sort and stream all reports to a client. The consumer
may use its own workspace, disjoint from both sorting arrays. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

variable {xs : List Triple} {Q k z : Nat}

def deliver (act : Cmd) := Cmd.seq produce (listPairs act)

def listCost (d N C T : Nat) := d*(40*N+16)+41*N+19+C*(T+5)

def Leaves (b c z N : Nat) (work : Nat → Prop) (m t : Mem) :=
  ∀ j, kept j → Away b (2*N) j → Away c (2*N) j → Away z N j → ¬work j → t j = m j

structure Space (H W b c z N : Nat) (work : Nat → Prop) : Prop where
  stack : 80 ≤ z
  top : Addr H W (z+N)
  sep : ∀ j, (b ≤ j ∧ j < b+2*N ∨ c ≤ j ∧ j < c+2*N) → Away z N j ∧ ¬work j

theorem deliver_eval (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) (signed : (xs.map (convert pos)).Pairwise tagsFirst)
    (ptr : m 33 = z) (stack : Space H W b c z xs.length work)
    (v : Visitor act H W T z xs.length work R (reports (sortedRows pos xs (w+k))))
    (initial : ∀ u, Intact b c xs.length m u → R u []) :
    ∃ t l, l ≤ listCost (w+k) xs.length (residualCount Q xs) T ∧
      Eval H W (deliver act) m t l ∧ R t (reports (sortedRows pos xs (w+k))) ∧
      Leaves b c z xs.length work m t := by
  obtain ⟨s,l,time,ev,ready,out,save⟩ := produce_eval pos h room read small fits bits
  obtain ⟨order,fit,len,eq⟩ := sortedRows_spec pos small fits signed
  have lo := room.buffers.src
  have hi := room.buffers.dst
  have base := (save 33 (by unfold kept; decide) (by omega) (by omega)).trans ptr
  have fr := SliceK.front_cases b c (w+k)
  have last : Addr H W (SliceK.front b c (w+k)+2*(sortedRows pos xs (w+k)).length) := by
    rcases fr with h|h
    · exact room.buffers.last.down (by omega)
    · exact room.buffers.far.down (by omega)
  obtain ⟨t,d,cost,run,ans,frame⟩ := listPairs_eval v (initial s save) order
    ready.zero ready.one base ready.src (by rw [len]; exact ready.count) out
    (by omega) stack.stack last stack.top (fun j hj top => stack.sep j (by omega))
    (Nat.le_of_eq len) fit bits
  rw [len,eq] at cost
  refine ⟨_,_,by unfold listCost; omega,ev.seq run,ans,?_⟩
  intro j hj left right away nw
  exact (frame j (by unfold kept at hj; omega) away nw).trans (save j hj left right)

end MSSC.RAM.Flow.OrderK
