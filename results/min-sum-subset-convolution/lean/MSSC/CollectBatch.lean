import MSSC.CollectTotals
import MSSC.CollectReady
import MSSC.CollectRow

/-! Read an arbitrary part of the request list while the corresponding
tensor answers are still in memory. Later calls can reuse the bank. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {H W V a b n r : Nat} {m t : Mem}

variable {α : Type} {β k i : Nat} {f g h : Table n} {pos : 0 < V}
    (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    {xs ys : List Request}

variable {q : Nat}

structure Batch (β k : Nat) (f g h : Table n) (i b H W q : Nat) (pos : 0 < V)
    (m : Mem) : Prop where
  sub : ∀ x ∈ parts, labels x ⊆ (part x).keys
  input : ∀ x ∈ parts, AxisK.Prepared β k q f g h (part x).plan.r m
  whole : ∀ x ∈ parts, (part x).plan.Whole (part x).field
  width : ∀ x ∈ parts, 2*n+2*((part x).maps i).bits+7 ≤ W
  lo : ∀ x ∈ parts, 135*2^n ≤ dest x
  hi : ∀ x ∈ parts, dest x < b
  slot : ∀ x ∈ parts, Addr H W (dest x)
  output : ∀ x ∈ parts,
    Available (part x) β k f g h i V b pos H W m (rows x) (labels x)

theorem batch_ready (hk : k ≤ β) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W)
    (rd : Batch parts part dest rows labels β k f g h i b H W q pos m)
    (perm : xs.Perm (allRequests parts part dest rows labels β k f g h i V))
    (space : ∀ x ∈ parts, dest x < a ∨ a+4*xs.length ≤ dest x) :
    (∀ e ∈ xs, Ready H W b pos m e) ∧ Apart a b pos xs := by
  have big := Nat.two_pow_pos n
  constructor
  · intro e he
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mp he)
    have lo := rd.lo x hx
    have hi := rd.hi x hx
    exact requests_ready (part x) β k f g h i V (dest x) (rows x) (labels x)
      (rd.sub x hx) (rd.input x hx) hk (rd.whole x hx) pos fits bits (rd.width x hx)
      (rd.slot x hx) (by omega) (by omega : 135*2^n ≤ b)
      (fun l hl => (rd.output x hx l hl).1) (fun l hl => (rd.output x hx l hl).2) e mem
  · intro e he
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp (perm.mem_iff.mp he)
    rw [requests_dst _ _ _ _ _ _ _ _ _ _ _ _ mem]
    refine ⟨space x hx,?_⟩
    intro y hy
    obtain ⟨u,hu,src⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hy)
    have lo := rd.lo x hx
    have hi := rd.hi x hx
    refine ⟨?_,by unfold Request.ptr; omega⟩
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp src
    change 134*2^n+l.1.val ≠ dest x
    have := l.1.isLt
    omega

theorem batch_eval (hk : k ≤ β) (fits : V ≤ 2^q) (bits : AxisK.digits n β q+4 ≤ W)
    (rd : Batch parts part dest rows labels β k f g h i b H W q pos m)
    (perm : xs.Perm (allRequests parts part dest rows labels β k f g h i V))
    (space : ∀ x ∈ parts, dest x < a ∨ a+4*xs.length ≤ dest x)
    (later : ∀ e ∈ ys, 80 ≤ e.dst)
    (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 24 = a) (rem : m 25 = xs.length)
    (base : m 29 = b) (mod : m 46 = V) (input : QuotaK.Tape m a (tape xs))
    (lo : 80 ≤ a) (last : Addr H W (a+4*xs.length)) (room : Enough W m (xs ++ ys)) :
    ∃ t, Eval H W command m t (23*xs.length+1) ∧ Enough W t ys ∧
      (∀ j, safe j → t j = m j + ↑(owed xs j)) ∧
      (∀ j, safe j → j ∉ parts.map dest → t j = m j) := by
  obtain ⟨ready,apart⟩ := batch_ready parts part dest rows labels hk fits bits rd perm space
  obtain ⟨t,ev,_,_,step⟩ := command_eval zero one ptr rem base mod ready input lo last apart room.first
  refine ⟨_,ev,?_,step,?_⟩
  · exact room.next (fun e he => step e.dst (by have := later e he; unfold safe; omega))
  · intro j hj missed
    rw [step _ hj,owed_perm perm,allRequests,owed_flatMap_off parts _ dest
      (fun x _ => requests_dst (part x) β k f g h i V (dest x) (rows x) (labels x)) missed,Int.natCast_zero,Int.add_zero]

end MSSC.RAM.Flow.CollectK
