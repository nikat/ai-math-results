import MSSC.PackDigits
import MSSC.PackTransfer

/-! The logical array of a refinement pass lives at a fixed offset
chosen by compilation. The middle-branch cutoff makes the offset at
most 2^n. All actual inputs and outputs of the pass consequently lie
in the logical array. -/
namespace MSSC.Edition2
open RAM RAM.Flow

structure Tape (g : Nat) where
  n : Nat
  β : Nat
  k : Nat
  left : Table n
  right : Table n
  m : Mem
  off : Nat
  large : g ≤ n
  hf : Bounded β left
  hg : Bounded β right
  hk : k ≤ β
  ready : Scale.Scaled β k left right m
  small : off ≤ 2^n
  floor : 10 < off

namespace Tape
variable {g : Nat}

def size (x : Tape g) := x.n+x.β

def arg (x : Tape g) (j : Fin 11) : Int := if j.val = 10 then x.off else x.m j.val

def data (x : Tape g) : Mem := fun j => x.m (x.off+j)

def scope (g : Nat) (H : Tape g → Nat) : Scope (Tape g) :=
  ⟨size,H,data,Fin 11,arg⟩

def ports (g : Nat) (H : Tape g → Nat) : Ports (scope g H) :=
  ⟨Fin.val,11,Fin.isLt⟩

def restore (x : Tape g) (d : Mem) : Mem := fun j =>
  if j < x.off then x.m j else d (j-x.off)

def Finished (x : Tape g) (d : Mem) (W : Nat) : Prop :=
  Refine.Counts W x.β x.k x.left x.right (x.restore d)

theorem source (x : Tape g) (H : Tape g → Nat) :
    Source (ports g H) x.off x (write x.m 10 x.off) := by
  refine ⟨fun _ => rfl,?_⟩
  intro j
  exact write_other (by have := x.floor; omega) _ _

theorem physical {x : Tape g} {d t : Mem} {W : Nat} (h : x.Finished d W)
    (ch : Change 11 x.off d (write x.m 10 x.off) t) :
    Refine.Counts W x.β x.k x.left x.right t := by
  have off := x.small
  have floor := x.floor
  have eq (j : Nat) (hj : j < 10 ∨ 2^x.n ≤ j ∧ x.off ≤ j) :
      t j = x.restore d j := by
    by_cases lo : j < x.off
    · rw [restore,ite_eq_left lo,ch.regs _ (by omega),write_other (by omega)]
    · rw [restore,ite_eq_right lo]
      conv => lhs; rw [← Nat.add_sub_of_le (Nat.le_of_not_lt lo)]
      exact ch.heap _
  have inp : Copy.Arrays x.β x.left x.right t :=
    h.arrays.frame (fun i hi => eq i (by unfold Copy.Protected Pack.base at hi; omega))
  have keep (i : Index x.n) (u : Nat) :
      t (recordAddr x.n i.val+u) = x.restore d (recordAddr x.n i.val+u) :=
    eq _ (by unfold recordAddr; omega)
  have base (i : Index x.n) : t (recordAddr x.n i.val) = x.restore d (recordAddr x.n i.val) :=
    keep i 0
  have cur : Refine.Current x.β x.k x.left x.right t :=
    ⟨inp,(eq 8 (by omega)).trans h.left,(eq 9 (by omega)).trans h.level,by
      intro i
      change MinimumOn _ _ (t (recordAddr x.n i.val))
      rw [base]; exact h.minima i⟩
  refine ⟨cur,?_,?_,?_,?_⟩
  · intro i
    rw [keep i 1,base]; exact h.zero i
  · intro i
    rw [keep i 2,base]; exact h.one i
  · intro i
    rw [keep i 1,keep i 2]; exact h.nonneg i
  · intro i
    rw [keep i 1,keep i 2]; exact h.fits i

end Tape
end MSSC.Edition2
