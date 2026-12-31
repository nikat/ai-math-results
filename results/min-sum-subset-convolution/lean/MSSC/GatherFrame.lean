import MSSC.GatherLoop
import MSSC.GatherInit

/-! Memory conditions for the two consecutive scans. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

theorem Separate.part (h : Separate x y z (2^n) b N)
    (first : b ≤ c) (last : c+3*L ≤ b+3*N) : Separate x y z (2^n) c L := by
  obtain ⟨u,v,w⟩ := h
  unfold Apart at u v w
  exact ⟨by unfold Apart; omega,by unfold Apart; omega,by unfold Apart; omega⟩

theorem raw_append {us vs : List OrderK.Triple} (left : OrderK.Raw m b us)
    (right : OrderK.Raw m (b+3*us.length) vs) : OrderK.Raw m b (us++vs) := by
  induction us generalizing b with
  | nil => simpa using right
  | cons e us ih =>
    obtain ⟨key,v,tag⟩ := e
    obtain ⟨k,d,t,tail⟩ := left
    rw [List.length_cons,show b+3*(us.length+1) = b+3+3*us.length by omega] at right
    exact ⟨k,d,t,ih tail right⟩

theorem Tables.regs (h : Tables m H W x y z g X Y Z)
    (save : ∀ j, 40 ≤ j → t j = m j) : Tables t H W x y z g X Y Z :=
  h.change (b:=80) (N:=0) (by decide) ⟨Or.inr h.lx,Or.inr h.ly,Or.inr h.lz⟩
    (fun j hj _ => save j hj)

theorem Tables.keep (h : Tables m H W x y z g X Y Z) (hi : 80 ≤ b)
    (off : Separate x y z (2^n) b N) (fr : Keep b N m t) :
    Tables t H W x y z g X Y Z := h.change hi off (fun j hj => fr j (by omega))

structure Input (m : Mem) (a b c : Nat) (xs ys : List (Label n)) : Prop where
  base : m 28 = b
  first : m 44 = a
  left : m 45 = xs.length
  second : m 47 = c
  right : m 48 = ys.length
  fst : LabelsAt m a xs
  snd : LabelsAt m c ys

structure Layout (H W a b c L N : Nat) : Prop where
  lo : 80 ≤ a
  mid : 80 ≤ b
  hi : 80 ≤ c
  left : Addr H W (a+2*L)
  dst : Addr H W (b+3*(L+N))
  right : Addr H W (c+2*N)
  sep : Apart a (2*L) b (3*(L+N))
  aux : Apart c (2*N) b (3*(L+N))

def safe (j : Nat) := (j < 2 ∨ 3 < j ∧ j < 13 ∨ 22 < j) ∧ j ≠ 30

instance (j : Nat) : Decidable (safe j) := by unfold safe; infer_instance

def Frame (b N : Nat) (m t : Mem) :=
  ∀ j, safe j → j < b ∨ b+3*N ≤ j → t j = m j

end MSSC.RAM.Flow.GatherK
