import MSSC.StageCore
import MSSC.CollectSum

/-! Fill just the dense word of each split packet. Its label pairs
and seven other header words are independent of the trial modulus.
Distinct occurrences may represent the same split. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {n i b z : Nat} {m t : Mem} {ls : List (Join.Label n)} (p : Part n)

def blank (i b : Nat) (ls : List (Join.Label n)) :=
  let M := 2^(p.maps i).bits
  let L := ls.length
  StageK.labels ls ++ StageK.header b M (PayK.payWeights b M L) L (2*n+(p.maps i).bits)
    (PayK.payLabels n b M L) 0 (mask p.field).val

def slot (z L : Nat) := z+2*L+1

theorem blank_length (i b : Nat) (ls : List (Join.Label n)) :
    (blank p i b ls).length = 2*ls.length+8 := by
  simp only [blank,List.length_append,StageK.labels_length,StageK.header_length]

theorem blank_zero (input : QuotaK.Tape m z (blank p i b ls)) :
    m (slot z ls.length) = 0 := by
  rw [blank,ShiftK.tape_append_iff,StageK.labels_length] at input
  exact input.2.2.1

variable (β k : Nat) (f g h : Table n) (V : Nat)

theorem install (input : QuotaK.Tape m z (blank p i b ls))
    (value : t (slot z ls.length) = ↑(p.gross β k f g h i V))
    (same : ∀ j, z ≤ j → j < z+2*ls.length+8 → j ≠ slot z ls.length → t j = m j) :
    QuotaK.Tape t z (StageK.packet p β k f g h i V b ls) := by
  rw [blank,ShiftK.tape_append_iff,StageK.labels_length] at input
  rw [StageK.packet,ShiftK.tape_append_iff,StageK.labels_length]
  unfold slot at same
  refine ⟨QuotaK.tape_congr input.1 ?_,(same _ (by omega) (by omega) (by omega)).trans input.2.1,
    value,QuotaK.tape_congr input.2.2.2 ?_⟩
  · intro j lo hi
    rw [StageK.labels_length] at hi
    exact same j lo (by omega) (by omega)
  · intro j lo hi
    change j < z+2*ls.length+1+1+6 at hi
    exact same j (by omega) (by omega) (by omega)

variable {α : Type} (parts : List α) (part : α → Part n) (base : α → Nat)
    (labels : α → List (Join.Label n))

def slotOf (x : α) := slot (base x) (labels x).length

def PacketApart :=
  parts.Pairwise fun x y =>
    base x + 2*(labels x).length+8 ≤ base y ∨ base y + 2*(labels y).length+8 ≤ base x

variable {parts base labels}

theorem PacketApart.nodup (sep : PacketApart parts base labels) :
    (parts.map (slotOf base labels)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp _ sep
  intro x y away
  unfold slotOf slot
  omega

theorem PacketApart.outside (sep : PacketApart parts base labels)
    {x : α} (hx : x ∈ parts) {j : Nat}
    (lo : base x ≤ j) (hi : j < base x+2*(labels x).length+8)
    (ne : j ≠ slotOf base labels x) : j ∉ parts.map (slotOf base labels) := by
  intro mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  have rel : ∀ ⦃u⦄, u ∈ parts → ∀ ⦃v⦄, v ∈ parts →
      u = v ∨ base u+2*(labels u).length+8 ≤ base v ∨ base v+2*(labels v).length+8 ≤ base u :=
    List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl)
      (sep.imp (fun h => .inr h)) (sep.imp (fun h => .inr h.symm))
  rcases rel hx hy with rfl | h
  · exact ne rfl
  · unfold slotOf slot at lo hi
    omega

variable (i V : Nat) (parts : List α) (base work : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    {xs : List Request}

theorem install_packets
    (low : ∀ x ∈ parts, 80 ≤ base x)
    (sep : PacketApart parts base labels)
    (keys : ∀ x ∈ parts, (labels x).Perm (part x).keys)
    (input : ∀ x ∈ parts, QuotaK.Tape m (base x) (blank (part x) i (work x) (labels x)))
    (perm : xs.Perm (parts.flatMap fun x =>
      requests (part x) β k f g h i V (slotOf base labels x) (rows x) (labels x)))
    (step : ∀ j, 80 ≤ j → t j = m j + ↑(owed xs j)) :
    (∀ x ∈ parts, QuotaK.Tape t (base x)
      (StageK.packet (part x) β k f g h i V (work x) (labels x))) ∧
    (∀ j, 80 ≤ j → j ∉ parts.map (slotOf base labels) → t j = m j) := by
  have frame (j : Nat) (hj : 80 ≤ j) (away : j ∉ parts.map (slotOf base labels)) :
      t j = m j := by
    rw [step j hj,owed_perm perm,owed_flatMap_off parts _ (slotOf base labels)
      (fun x _ => requests_dst (part x) β k f g h i V (slotOf base labels x) (rows x) (labels x))
      away,Int.natCast_zero,Int.add_zero]
  refine ⟨?_,frame⟩
  intro x hx
  have lo := low x hx
  refine install (part x) β k f g h V (input x hx) ?_ ?_
  · change t (slotOf base labels x) = _
    rw [step _ (by unfold slotOf slot; omega),owed_perm perm,
      owed_parts β k f g h i V parts part (slotOf base labels) rows labels sep.nodup keys hx]
    rw [slotOf,blank_zero _ (input x hx),Int.zero_add]
  · intro j start stop ne
    exact frame j (by omega) (sep.outside hx start stop ne)

end MSSC.RAM.Flow.CollectK
