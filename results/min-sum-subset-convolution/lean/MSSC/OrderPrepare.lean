import MSSC.OrderPack
import MSSC.OrderProduct

/-! Point the sorter at a fresh copy of the encoded records. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W w D r a b c j i k N Q L : Nat} {m t : Mem}

variable {xs : List Triple}

structure Layout (H W a b c N : Nat) : Prop where
  src : 80 ≤ a
  last : Addr H W (a+3*N)
  buffers : Banks H W b c N
  sep : a+3*N ≤ b ∨ b+2*N ≤ a
  aux : a+3*N ≤ c ∨ c+2*N ≤ a

structure Header (m : Mem) (Q a b c N k : Nat) : Prop where
  src : m 28 = a
  dst : m 29 = b
  count : m 30 = N
  alt : m 31 = c
  digits : m 32 = k
  modulus : m 46 = Q

def prepare := Cmd.seq packStart (.seq packLoop packEnd)

theorem prepare_eval (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs)
    (small : Small w xs) (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W) :
    ∃ t, Eval H W prepare m t (18*xs.length+10) ∧
      t 20 = b ∧ t 21 = c ∧ t 22 = xs.length ∧ t 23 = ↑(w+k : Nat) ∧
      Tape t b (xs.map (convert pos)) ∧
      (∀ j, kept j → j < b ∨ b+2*xs.length ≤ j → t j = m j) := by
  have lo := room.src
  have hi := room.buffers.src
  have regs := room.last.down (j:=46) (by omega)
  have hb := room.buffers.last.down (j:=b) (by omega)
  have hc := room.buffers.far.down (j:=c) (by omega)
  have hr := room.last.down (j:=xs.length) (by omega)
  obtain ⟨s,ev,z,o,ptr,dst,len,fr⟩ := packStart_eval h.src h.dst h.count regs
    (room.last.down (by omega)) hb hr
  have same (j : Nat) (hj : j < 2 ∨ 3 < j ∧ j < 10 ∨ 23 < j) : s j = m j :=
    fr j (by omega) (by omega) (by omega) (by omega) (by omega)
  have state : Cursor s Q a b xs.length :=
    ⟨z,o,ptr,dst,len,(same _ (by decide)).trans h.modulus⟩
  obtain ⟨u,run,tape,hold⟩ := packLoop_eval pos state
    (raw_congr read (fun j hj _ => same j (by omega))) lo hi room.last
    (room.buffers.last.down (by omega)) room.sep small fits bits
  have fix (j : Nat) (hj : 23 < j ∧ j ≤ 46) : u j = m j :=
    (hold j (by unfold spared; omega) (by omega)).trans (same j (by omega))
  obtain ⟨t,finish,d,e,f,g,keep⟩ := packEnd_eval
    ((fix _ (by decide)).trans h.dst) ((fix _ (by decide)).trans h.count)
    ((fix _ (by decide)).trans h.alt) ((fix _ (by decide)).trans h.digits)
    ((hold 2 (by decide) (by omega)).trans z) regs hb hc hr
    (Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self (w+k)) 2) (by omega))
  rw [show 18*xs.length+10 = 5+(18*xs.length+1+4) by omega]
  refine ⟨_,ev.seq (run.seq finish),d,e,f,g,tape_congr tape (fun j hj _ => keep j (by omega)),?_⟩
  intro j hj away
  unfold kept at hj
  exact (keep j (by omega)).trans ((hold j (by unfold spared; omega) away).trans (same j (by omega)))

end MSSC.RAM.Flow.OrderK
