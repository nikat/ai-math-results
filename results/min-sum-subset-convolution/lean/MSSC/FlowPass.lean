import MSSC.FlowStep
import MSSC.KronWidth

/-! A complete signed scatter pass. The width premise allows a full
list of worst-case increments at every destination, so it suffices
even when a cancellation occurs only on the last update. -/
namespace MSSC.RAM.Flow.Scatter
variable {H W ptr n dst B w : Nat} {m : Mem} {xs : List Entry} {c : Int}

theorem updated_low (m : Mem) (n ptr dst : Nat) (c : Int) (far : 8 < dst)
    (j : Nat) (low : j < 2) : updated m n ptr dst c j = m j := by
  have ne : j ≠ dst := by omega
  have a : j ≠ 4 := by omega
  have b : j ≠ 5 := by omega
  have d : j ≠ 6 := by omega
  have e : j ≠ 7 := by omega
  have f : j ≠ 8 := by omega
  simp [updated,write,ne,a,b,d,e,f]

def Room (m : Mem) (xs : List Entry) (B w : Nat) : Prop :=
  ∀ a ∈ xs, (m a.1).natAbs + xs.length*B ≤ 2^w

theorem room_next (h : Room m ((dst,c)::xs) B w) (delta : c.natAbs ≤ B)
    (far : ∀ a ∈ xs, 8 < a.1) (ptr : Nat) :
    Room (updated m xs.length ptr dst c) xs B w := by
  intro a ha
  rw [updated_cell _ _ _ _ _ _ (far a ha)]
  have small : (if a.1 = dst then c else 0).natAbs ≤ B := by
    split
    · exact delta
    · exact Nat.zero_le _
  have hi := h a (List.mem_cons_of_mem _ ha)
  rw [List.length_cons,Nat.succ_mul] at hi
  have le := Int.natAbs_add_le (m a.1) (if a.1 = dst then c else 0)
  omega

theorem pass (header : Header m xs.length ptr) (stream : Stream m ptr xs)
    (base : 8 < ptr) (last : Addr H W (ptr+2*xs.length)) (bits : w+2 ≤ W)
    (entries : ∀ a ∈ xs, 8 < a.1 ∧ a.1 < ptr ∧ a.2.natAbs ≤ B)
    (room : Room m xs B w) :
    ∃ t, Eval H W code m t (10*xs.length+1) ∧ Header t 0 (ptr+2*xs.length) ∧
      (∀ j, 8 < j → t j = m j + increments j xs) ∧ (∀ j, j < 2 → t j = m j) := by
  induction xs generalizing m ptr with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    refine ⟨m,.done (last.down (by omega)) (by rw [header.count]; decide),header,?_,fun _ _ => rfl⟩
    intro j _
    rw [increments,Int.add_zero]
  | cons a xs ih =>
    obtain ⟨dst,c⟩ := a
    have hd : 8 < dst ∧ dst < ptr ∧ c.natAbs ≤ B := entries _ List.mem_cons_self
    obtain ⟨far,lo,delta⟩ := hd
    have small : (m dst).natAbs + ((dst,c)::xs).length * B ≤ 2^w :=
      room _ List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul] at small
    have fit (v : Int) (h : v.natAbs ≤ 2^w) : Data W v :=
      Nat.le_trans (Kron.width_of_pow h) bits
    rw [List.length_cons] at last header
    have step := body_eval header stream far lo (last.down (by omega))
      (last.down (by omega)) (fit c (by omega)) (fit (m dst) (by omega))
      (fit (m dst+c) (by have := Int.natAbs_add_le (m dst) c; omega))
    have h' := updated_header header far c
    have e' : ∀ a ∈ xs, 8 < a.1 ∧ a.1 < ptr+2 ∧ a.2.natAbs ≤ B := by
      intro a ha
      obtain ⟨l,u,d⟩ := entries a (List.mem_cons_of_mem _ ha)
      exact ⟨l,by omega,d⟩
    have r' := room_next room delta (fun a ha => (e' a ha).1) ptr
    have endEq : ptr+2+2*xs.length = ptr+2*(xs.length+1) := by omega
    obtain ⟨t,ev,final,cells,low⟩ := ih h' (stream_next stream far lo _)
      (by omega) (last.down (by omega)) e' r'
    rw [endEq] at final
    rw [List.length_cons]
    refine ⟨t,?_,final,?_,?_⟩
    · rw [show 10*(xs.length+1)+1 = 1+8+1+(10*xs.length+1) by omega]
      exact .again (last.down (by omega)) (by rw [header.count]; omega) step
        (last.down (by omega)) (by rw [h'.zero]; decide) ev
    · intro j hj
      rw [cells j hj,updated_cell _ _ _ _ _ _ hj,increments,Int.add_assoc]
    · intro j hj
      rw [low j hj,updated_low _ _ _ _ _ far j hj]

end MSSC.RAM.Flow.Scatter
