import MSSC.GatherStep

/-! Process one label stream at a fixed key. The source indices and
all three tables remain available for subsequent passes. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

def scan (side : Bool) := Cmd.loop 22 2 (step side)

def rate (side : Bool) := 13 + lookupCost side

theorem scan_eval (side : Bool) (h : Tables m H W x y z g X Y Z)
    (p : StateAt m a b xs.length) (src : LabelsAt m a xs)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+2*xs.length))
    (far : Addr H W (b+3*xs.length)) (apart : Apart a (2*xs.length) b (3*xs.length))
    (off : Separate x y z (2^n) b xs.length)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (bits : n+B+4 ≤ W) :
    ∃ t, Eval H W (scan side) m t (rate side*xs.length+1) ∧
      t 21 = ↑(b+3*xs.length : Nat) ∧
      OrderK.Raw t b (xs.map (record side g X Y Z)) ∧ Keep b xs.length m t := by
  have reg := last.down (j:=22) (by omega)
  induction xs generalizing a b m with
  | nil =>
    refine ⟨m,?_,?_,by trivial,fun _ _ _ => rfl⟩
    · rw [List.length_nil,Nat.mul_zero]
      exact .done reg (by rw [p.len]; simp)
    · simpa using p.dst
  | cons i xs ih =>
    change m a = i.1.val ∧ m (a+1) = i.2.val ∧ LabelsAt m (a+2) xs at src
    obtain ⟨fst,snd,tail⟩ := src
    rw [List.length_cons] at p last far apart off ⊢
    obtain ⟨s,ev,state,key,val,tag,keep⟩ := step_eval side i h p fst snd lo hi last
      (far.down (by omega)) hx hy hz bits
    obtain ⟨dx,dy,dz⟩ := off
    unfold Apart at apart dx dy dz
    have state' := h.change hi (N:=1)
      ⟨by unfold Apart; omega,by unfold Apart; omega,by unfold Apart; omega⟩
      (fun j hj => keep j (by omega))
    have read : LabelsAt s (a+2) xs :=
      tail.change (fun j hj top => keep j (by omega) (by omega))
    obtain ⟨t,run,dst,raw,save⟩ := ih state' state read (by omega) (by omega)
      (last.down (by omega)) (far.down (by omega)) (by unfold Apart; omega)
      ⟨by unfold Apart; omega,by unfold Apart; omega,by unfold Apart; omega⟩
    rw [show rate side*(xs.length+1)+1 =
      1+(5+(lookupCost side+6))+1+(rate side*xs.length+1) by
        rw [Nat.mul_succ]; unfold rate; omega]
    have head : (record side g X Y Z i).1 = g.val := by cases side <;> rfl
    refine ⟨_,.again reg (by rw [p.len]; omega) ev (reg.down (by decide))
      (Int.le_of_eq state.zero) run,?_,?_,?_⟩
    · rw [show b+3*(xs.length+1) = b+3+3*xs.length by omega]
      exact dst
    · rw [List.map_cons]
      generalize e : record side g X Y Z i = row at *
      obtain ⟨s₀,v₀,d₀⟩ := row
      exact ⟨(save b (by omega) (by omega)).trans (key.trans (congrArg Int.ofNat head.symm)),
        (save (b+1) (by omega) (by omega)).trans val,
        (save (b+2) (by omega) (by omega)).trans tag,raw⟩
    · intro j hj away
      exact (save j hj (by omega)).trans (keep j hj (by omega))

end MSSC.RAM.Flow.GatherK
