import MSSC.OrderPartition
import MSSC.OrderSwitch
import MSSC.SlicePower

/-! Rotate the two buffers once per key bit. The caller obtains
the final buffer address in register 20, including for zero bits. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

def tick := Cmd.seq splitCmd switch

def preserve (j : Nat) := j < 5 ∨ 6 < j ∧ j < 10 ∨ j = 22 ∨ 23 < j

instance (j : Nat) : Decidable (preserve j) := by unfold preserve; infer_instance

def Frame (a b N : Nat) (m t : Mem) :=
  ∀ j, preserve j → j < a ∨ a+2*N ≤ j → j < b ∨ b+2*N ≤ j → t j = m j

theorem tick_eval (ready : Ready m (2^i) a b xs.length) (rem : m 23 = ↑(r+1 : Nat))
    (room : Banks H W a b xs.length) (src : Tape m a xs) (budget : i+(r+1) ≤ w)
    (fit : Fit w xs) (bits : w+4 ≤ W) :
    ∃ t l, l = 35*xs.length+14 ∧ Eval H W tick m t l ∧
      Ready t (2^(i+1)) b a xs.length ∧ t 23 = r ∧
      Tape t b (partition (2^i) xs) ∧ Frame a b xs.length m t := by
  have lo := room.src
  have hi := room.dst
  obtain ⟨s,l,cost,run,out,save⟩ := split_eval ready room src (Nat.two_pow_pos _) fit bits
  have h := ready.preserve hi save
  have dd : Data W (↑(2^i*2 : Nat)) :=
    Nat.le_trans (Kron.width_of_pow (m:=w) (by
      rw [Int.natAbs_natCast,←Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      (by omega)
  have ctr : Data W (r : Int) := Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self r) 2)
    (by omega)
  obtain ⟨t,ev,next,sa,sb,count,keep⟩ :=
    switch_eval h.zero h.one h.divisor h.src h.dst
      ((save 23 (by decide) (by decide) (by omega)).trans rem)
      (room.last.down (by omega)) (room.last.down (by omega)) (room.far.down (by omega)) dd ctr
  have fixed (j : Nat) (hj : preserve j) : t j = s j := by
    unfold preserve at hj
    exact keep j (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [←Nat.pow_succ] at next
  refine ⟨_,_,by omega,run.seq ev,⟨(fixed _ (by decide)).trans h.zero,
    (fixed _ (by decide)).trans h.one,(fixed _ (by decide)).trans h.two,
    next,sa,sb,(fixed _ (by decide)).trans h.count⟩,count,?_,?_⟩
  · exact tape_congr out (fun j hj _ => fixed j (by unfold preserve; omega))
  · intro j hj _ away
    exact (fixed j hj).trans (save j (by unfold preserve at hj; omega)
      (by unfold preserve at hj; omega) away)

end MSSC.RAM.Flow.OrderK
