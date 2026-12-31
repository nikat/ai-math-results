import MSSC.RingLoop
import MSSC.RingRoute

/-! Connect the two forward transforms to the last transform.
The spare buffer receives the transposed products. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

variable {f g : Nat → Int}

def protectedCell (j : Nat) := reserved j ∧ (j < 64 ∨ 80 ≤ j)

def joinRows (u : Nat) := Cmd.seq enter (.seq (evaluateRows u) leave)

theorem joinRows_eval (room : Scratch H W x y z v V) (layout : Panel H W a b c R (v+2*V))
    (cap : Q*N ≤ R) (space : block u Q ≤ V) (pos : 0 < Q) (digit : 0 < u) (rows : 0 < N)
    (ptr : Pointers x y z v m) (zero : m 2 = 0) (src : m 31 = a) (spare : m 32 = b)
    (other : m 20 = c) (power : m 29 = n) (len : m 46 = Q) (count : m 22 = ↑(Q*N : Nat))
    (hf : BoundedTape (Q*N) w f) (hg : BoundedTape (Q*N) w g)
    (left : Tape a (Q*N) f m) (right : Tape c (Q*N) g m)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k) (bits : rowWidth u Q k w ≤ W)
    (hn : Data W (n : Int)) :
    ∃ t l, l ≤ 8+(loopCost u Q k N+5) ∧ Eval H W (joinRows u) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 20 = b ∧ t 21 = a ∧ t 29 = n ∧ t 46 = Q ∧
      Tape b (Q*N) (inter Q N f g) t ∧
      (∀ j, protectedCell j → Outside x v V j → j < b ∨ b+Q*N ≤ j → t j = m j) := by
  have lx := room.start
  have lv := room.low.2.2
  have ax := layout.first
  have cx := layout.second
  have bx := layout.dest
  have ha := layout.left.last.down (j:=a) (by omega)
  have hb := layout.left.far.down (j:=b) (by omega)
  have hc := layout.right.last.down (j:=c) (by omega)
  have := Nat.le_mul_of_pos_left N pos
  obtain ⟨s,prep,sn,sN,rem,sa,sc,sb,oa,ob,first⟩ := enter_eval zero src spare other power len
    count pos room.regs ha hb hc hn (layout.left.last.down (by omega))
  obtain ⟨px,py,pz,pv⟩ := ptr
  have state : Progress a b c x y z v Q N 0 N f g s := by
    refine ⟨⟨(first _ (by decide)).trans px,(first _ (by decide)).trans py,
      (first _ (by decide)).trans pz,(first _ (by decide)).trans pv⟩,
      (first _ (by decide)).trans len,sN,rem,by simpa using sa,by simpa using sc,
      by simpa using sb,?_,?_,fun _ hj => by omega⟩
    · exact fun i hi => (first _ (by omega)).trans (left i hi)
    · exact fun i hi => (first _ (by omega)).trans (right i hi)
  obtain ⟨s',l,cost,run,product,save⟩ :=
    loop_eval room layout cap space pos digit rows hf hg dim fits bits (Nat.zero_add N) state
  have safe (j : Nat) (hj : Fixed j) (lo : j < 80) : s' j = s j :=
    save j hj (.inl (by omega)) (.inl (by omega))
  obtain ⟨t,last,tz,to,tb,ta,tn,frame⟩ := leave_eval
    ((safe _ (by decide) (by decide)).trans sn)
    ((safe _ (by decide) (by decide)).trans oa)
    ((safe _ (by decide) (by decide)).trans ob) room.regs ha hb hn
  refine ⟨_,_,Nat.add_le_add_left (Nat.add_le_add_right cost _) _,prep.seq (run.seq last),
    tz,to,tb,ta,tn,?_,?_,?_⟩
  · exact (frame _ (by decide)).trans ((safe _ (by decide) (by decide)).trans state.len)
  · exact fun i hi => (frame _ (by omega)).trans (product i hi)
  · intro j hj free away
    unfold protectedCell reserved at hj
    exact (frame _ (by omega)).trans ((save j (by unfold Fixed Cell reserved; omega)
      free away).trans (first _ (by omega)))

end MSSC.RAM.Flow.RingK
