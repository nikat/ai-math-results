import MSSC.OrderTick

/-! Sorting any number of bits, including zero, using two
alternating record buffers and a fixed program. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

open SliceK (front)

def loop := Cmd.loop 23 2 tick

theorem loop_eval (ready : Ready m (2^i) a b xs.length) (rem : m 23 = r)
    (room : Banks H W a b xs.length) (src : Tape m a (arrange xs i)) (budget : i+r ≤ w)
    (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l = r*(35*xs.length+16)+1 ∧ Eval H W loop m t l ∧
      Ready t (2^(i+r)) (front a b r) (front b a r) xs.length ∧
      Tape t (front a b r) (arrange xs (i+r)) ∧ Frame a b xs.length m t := by
  have reg := room.last.down (j:=23) (by have := room.src; omega)
  induction r generalizing i a b m with
  | zero =>
    exact ⟨_,1,by simp,.done reg (by omega),ready,src,fun _ _ _ _ => rfl⟩
  | succ r ih =>
    have perm := arrange_perm xs i
    have valid : Fit w (arrange xs i) := fun e he => fit e (perm.mem_iff.mp he)
    obtain ⟨s,l,cost,ev,state,rem',out,save⟩ := tick_eval (i:=i)
      (xs:=arrange xs i) (a:=a) (b:=b) (by rwa [perm.length_eq]) rem (by rwa [perm.length_eq]) src
      budget valid bits
    rw [perm.length_eq] at cost state save
    obtain ⟨t,l',time,tail,done,result,keep⟩ := ih state rem' room.flip out (by omega)
    rw [show i+(r+1) = i+1+r by omega,front,front]
    refine ⟨_,_,?_,.again reg (by omega) ev (reg.down (by decide)) (Int.le_of_eq state.zero)
      tail,done,result,fun j hj left right =>
        (keep j hj right left).trans (save j hj left right)⟩
    rw [Nat.succ_mul]
    omega


def sort := Cmd.seq init loop

def safe (j : Nat) := j < 2 ∨ 6 < j ∧ j < 10 ∨ j = 22 ∨ 23 < j

theorem sort_exact (room : Banks H W a b xs.length)
    (src : m 20 = a) (dst : m 21 = b) (size : m 22 = xs.length) (digits : m 23 = k)
    (read : Tape m a xs) (budget : k ≤ w) (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l = k*(35*xs.length+16)+5 ∧ Eval H W sort m t l ∧
      Ready t (2^k) (front a b k) (front b a k) xs.length ∧
      Tape t (front a b k) (arrange xs k) ∧
      (∀ j, safe j → j < a ∨ a+2*xs.length ≤ j → j < b ∨ b+2*xs.length ≤ j → t j = m j) := by
  have lo := room.src
  obtain ⟨s,ev,z,o,two,first,save⟩ := init_eval (m:=m) (room.last.down (by omega))
  have ready : Ready s (2^0) a b xs.length :=
    ⟨z,o,two,first,(save _ (by decide)).trans src,(save _ (by decide)).trans dst,
      (save _ (by decide)).trans size⟩
  have tape : Tape s a (arrange xs 0) := tape_congr read (fun j hj _ => save j (by omega))
  obtain ⟨t,l,cost,run,state,out,keep⟩ := loop_eval ready ((save _ (by decide)).trans digits)
    room tape (by omega) fit bits
  rw [Nat.zero_add] at state out
  refine ⟨_,_,by omega,ev.seq run,state,out,?_⟩
  intro j hj left right
  unfold safe at hj
  exact (keep j (by unfold preserve; omega) left right).trans (save j (by omega))

/-- Compatibility bound for estimates based on the maximal branch charge. -/
theorem sort_eval (room : Banks H W a b xs.length)
    (src : m 20 = a) (dst : m 21 = b) (size : m 22 = xs.length) (digits : m 23 = k)
    (read : Tape m a xs) (budget : k ≤ w) (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ k*(40*xs.length+16)+5 ∧ Eval H W sort m t l ∧
      Ready t (2^k) (front a b k) (front b a k) xs.length ∧
      Tape t (front a b k) (arrange xs k) ∧
      (∀ j, safe j → j < a ∨ a+2*xs.length ≤ j → j < b ∨ b+2*xs.length ≤ j → t j = m j) := by
  obtain ⟨t,l,cost,run,state,out,keep⟩ := sort_exact room src dst size digits read budget fit bits
  have le := Nat.mul_le_mul_left k (show 35*xs.length+16 ≤ 40*xs.length+16 by omega)
  exact ⟨_,_,by omega,run,state,out,keep⟩

end MSSC.RAM.Flow.OrderK
