import MSSC.OrderPass
import MSSC.OrderRoute

/-! Partition by one binary digit using two scans of the same input.
A pass costs fifteen steps per record and five more per acceptance.
The two acceptance counts sum to the input length. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

structure Banks (H W a b N : Nat) : Prop where
  src : 80 ≤ a
  dst : 80 ≤ b
  last : Addr H W (a+4*N)
  far : Addr H W (b+4*N)
  sep : a+4*N ≤ b ∨ b+4*N ≤ a

theorem Banks.flip (h : Banks H W a b N) : Banks H W b a N :=
  ⟨h.dst,h.src,h.far,h.last,h.sep.symm⟩

structure Ready (m : Mem) (D a b N : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  two : m 4 = 2
  divisor : m 5 = D
  src : m 20 = a
  dst : m 21 = b
  count : m 22 = N

def Stable (b N : Nat) (m t : Mem) :=
  ∀ j, j ≠ 6 → j < 10 ∨ 19 < j → j < b ∨ b+2*N ≤ j → t j = m j

theorem Ready.preserve (h : Ready m D a b N) (away : 80 ≤ b) (keep : Stable b r m t) :
    Ready t D a b N :=
  ⟨(keep _ (by decide) (by decide) (.inl (by omega))).trans h.zero,
   (keep _ (by decide) (by decide) (.inl (by omega))).trans h.one,
   (keep _ (by decide) (by decide) (.inl (by omega))).trans h.two,
   (keep _ (by decide) (by decide) (.inl (by omega))).trans h.divisor,
   (keep _ (by decide) (by decide) (.inl (by omega))).trans h.src,
   (keep _ (by decide) (by decide) (.inl (by omega))).trans h.dst,
   (keep _ (by decide) (by decide) (.inl (by omega))).trans h.count⟩

def half (v : Nat) := Cmd.seq (route v) scan

theorem half_eval (ready : Ready m D a b xs.length) (room : Banks H W a b xs.length)
    (cursor : (if v = 0 then m 21 else m 11) = c) (low : b ≤ c) (high : c ≤ b+2*xs.length)
    (src : Tape m a xs) (pos : 0 < D) (small : v ≤ 1)
    (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l = 15*xs.length+5*(select D v xs).length+(if v = 0 then 5 else 4) ∧ Eval H W (half v) m t l ∧
      t 11 = ↑(c+2*(select D v xs).length : Nat) ∧
      Tape t c (select D v xs) ∧ Stable c (select D v xs).length m t := by
  have lo := room.src
  have hi := room.dst
  have sep := room.sep
  obtain ⟨s,init,control,frame⟩ := route_eval ready.zero ready.one ready.two ready.divisor
    ready.src cursor ready.count small (room.last.down (by omega)) (room.last.down (by omega))
    (room.far.down (by omega)) (room.last.down (by omega))
  obtain ⟨t,l,cost,ev,ptr,out,save⟩ := scan_eval control
    (tape_congr src (fun j hj _ => frame j (by omega) (by omega))) pos small lo (by omega)
    (room.last.down (by omega)) (room.far.down (by omega)) (by omega) fit bits
  exact ⟨_,_,by split <;> omega,init.seq ev,ptr,out,
    fun j hj high away => (save j high away).trans (frame j hj high)⟩

def splitCmd := Cmd.seq (half 0) (half 1)

theorem split_eval (ready : Ready m D a b xs.length) (room : Banks H W a b xs.length)
    (src : Tape m a xs) (pos : 0 < D) (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l = 35*xs.length+9 ∧ Eval H W splitCmd m t l ∧
      Tape t b (partition D xs) ∧ Stable b xs.length m t := by
  have lo := room.src
  have hi := room.dst
  have sep := room.sep
  have len := (partition_perm D xs).length_eq
  rw [partition,List.length_append] at len
  obtain ⟨s,l,first,ev,ptr,left,save⟩ :=
    half_eval (v:=0) (c:=b) ready room ready.dst (by omega) (by omega) src pos
      (by decide) fit bits
  have fresh : Tape s a xs := tape_congr src (fun j hj top => save j (by omega)
    (by omega) (by omega))
  obtain ⟨t,r,second,work,_,right,keep⟩ :=
    half_eval (v:=1) (c:=b+2*(select D 0 xs).length) (ready.preserve hi save) room
      ptr (by omega) (by omega) fresh pos (by decide) fit bits
  refine ⟨_,_,?_,ev.seq work,tape_append ?_ right,?_⟩
  · simp only [ite_true,ite_false,Nat.one_ne_zero] at first second
    omega
  · exact tape_congr left (fun j hj top => keep j (by omega) (by omega) (by omega))
  · intro j hj hk away
    exact (keep j hj hk (by omega)).trans (save j hj hk (by omega))

end MSSC.RAM.Flow.OrderK
