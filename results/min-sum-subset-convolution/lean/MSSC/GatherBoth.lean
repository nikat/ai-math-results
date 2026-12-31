import MSSC.GatherFrame

/-! Assemble both lists in a contiguous array and leave the combined
length in register 30 for the modular trial. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

def gather := Cmd.seq init (.seq (scan true) (.seq switch (scan false)))

theorem gather_eval (h : Tables m H W x y z g X Y Z) (src : Input m a b c xs ys)
    (room : Layout H W a b c xs.length ys.length)
    (off : Separate x y z (2^n) b (xs.length+ys.length))
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (bits : n+B+4 ≤ W) :
    ∃ t, Eval H W gather m t (19*xs.length+16*ys.length+10) ∧
      t 30 = ↑(xs.length+ys.length : Nat) ∧
      OrderK.Raw t b (outputRows g X Y Z xs ys) ∧ Frame b (xs.length+ys.length) m t := by
  have lo := room.lo
  have mid := room.mid
  have hi := room.hi
  have regs := room.dst.down (j:=48) (by omega)
  have sep := room.sep
  have aux := room.aux
  unfold Apart at sep aux
  obtain ⟨p,start,z₀,o₀,ptr,len,dst,tot,fr⟩ := init_eval src.first src.left src.base src.right
    regs (room.left.down (by omega)) (room.dst.down (by omega)) (room.dst.down (by omega))
  have keep (j : Nat) (hj : safe j) : p j = m j := by
    unfold safe at hj
    exact fr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t₁ := h.regs (t:=p) (fun j hj => keep j (by unfold safe; omega))
  have s₁ : StateAt p a b xs.length := ⟨z₀,o₀,ptr,dst,len⟩
  have left := off.part (c:=b) (L:=xs.length) (by omega) (by omega)
  obtain ⟨q,read,next,lrows,save⟩ := scan_eval true t₁ s₁
    (src.fst.change (fun j hj _ => keep j (by unfold safe; omega))) lo mid room.left
    (room.dst.down (by omega)) (by unfold Apart; omega) left hx hy hz bits
  have t₂ := t₁.keep mid left save
  have inReg (j : Nat) (hj : safe j) (low : j ≤ 48) :=
    (save j (by unfold safe at hj; omega) (by omega)).trans (keep j hj)
  obtain ⟨u,turn,ptr',len',hold⟩ := switch_eval ((save 2 (by decide) (by omega)).trans z₀)
    ((inReg 47 (by decide) (by decide)).trans src.second)
    ((inReg 48 (by decide) (by decide)).trans src.right) regs
    (room.right.down (by omega)) (room.right.down (by omega))
  have t₃ := t₂.regs (t:=u) (fun j hj => hold j (by omega) (by omega))
  have fix (j : Nat) (hj : j < 13 ∨ 22 < j) (away : j < b ∨ b+3*xs.length ≤ j) :=
    (hold j (by omega) (by omega)).trans (save j hj away)
  have s₂ : StateAt u c (b+3*xs.length) ys.length :=
    ⟨(fix 2 (by decide) (by omega)).trans z₀,(fix 3 (by decide) (by omega)).trans o₀,
      ptr',(hold 21 (by decide) (by decide)).trans next,len'⟩
  have snd := src.snd.change (t:=u) (fun j hj top => (fix j (by omega) (by omega)).trans
    (keep j (by unfold safe; omega)))
  obtain ⟨t,run,_,rrows,frame⟩ := scan_eval false t₃ s₂ snd hi (by omega) room.right
    (room.dst.down (by omega)) (by unfold Apart; omega) (off.part (by omega) (by omega))
    hx hy hz bits
  have kept (j : Nat) (hj : j < 13 ∨ 22 < j) (away : j < b ∨ b+3*(xs.length+ys.length) ≤ j) :=
    (frame j hj (by omega)).trans (fix j hj (by omega))
  rw [show 19*xs.length+16*ys.length+10 =
    6+(rate true*xs.length+1+(2+(rate false*ys.length+1))) by
      change _ = 6+(19*xs.length+1+(2+(16*ys.length+1)))
      omega]
  refine ⟨_,start.seq (read.seq (turn.seq run)),(kept 30 (by decide) (by omega)).trans tot,
    raw_append ?_ ?_,fun j hj away => (kept j (by unfold safe at hj; omega) away).trans (keep j hj)⟩
  · apply OrderK.raw_congr lrows
    rw [List.length_map]
    intro j hj top
    exact (frame j (by omega) (by omega)).trans (hold j (by omega) (by omega))
  · rw [List.length_map]
    exact rrows

end MSSC.RAM.Flow.GatherK
