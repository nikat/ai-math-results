import MSSC.BundleRound

/-! A fixed instruction sequence visits the pointer table. It sums
both counts and capacities. The loop registers are below the first
live minimum at every positive dimension. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

structure Job where
  ptr : Nat
  count : Nat
  cap : Nat
  price : Nat

def fixed (R : Nat → Prop) (j : Nat) := R j ∧ j ≠ 49

def live (R : Nat → Prop) (j : Nat) :=
  fixed R j ∨ j = 46 ∨ 50 ≤ j ∧ j ≤ 54 ∨ 56 ≤ j ∧ j ≤ 63

def held (R : Nat → Prop) (j : Nat) := live R j ∨ 64 ≤ j ∧ j ≤ 68

def SafeRegs (R : Nat → Prop) :=
  ∀ j, R j → j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 27 ∧ j ≠ 55 ∧ (j < 64 ∨ 68 < j)

def Runs (c : Cmd) (V H W : Nat) (R : Nat → Prop) (v : Mem) (e : Job) :=
  Addr H W e.ptr ∧
  ∀ m, Anchor (fixed R) v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 49 = e.ptr →
    ∃ t l, l ≤ e.price ∧ Eval H W c m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 27 = e.count ∧ t 55 = e.cap ∧ (∀ j, held R j → t j = m j)

def dispatch (c : Cmd) := Cmd.seq (.op (.load 49 65)) c

theorem dispatch_eval {e : Job} (job : Runs c V H W R v e)
    (anc : Anchor (fixed R) v m) (z : m 2 = 0) (one : m 3 = 1) (mod : m 46 = V)
    (src : m 65 = a) (input : m a = e.ptr) (reg : Addr H W 79) (far : Addr H W a) :
    ∃ t l, l ≤ 1+e.price ∧ Eval H W (dispatch c) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 27 = e.count ∧ t 55 = e.cap ∧ (∀ j, held R j → t j = m j) := by
  have load := Eval.load (reg.down (j:=49) (by decide)) (reg.down (j:=65) (by decide)) far
    job.1.data src input
  let u := write m 49 e.ptr
  have same (j : Nat) (ne : j ≠ 49) : u j = m j := write_other ne _ _
  obtain ⟨t,l,time,ev,zero,unit,count,cap,fr⟩ := job.2 u
    (fun j hj => (same j hj.2).trans (anc j hj))
    ((same 2 (by decide)).trans z) ((same 3 (by decide)).trans one)
    ((same 46 (by decide)).trans mod) (write_same ..)
  refine ⟨_,_,Nat.add_le_add_left time _,load.seq ev,zero,unit,count,cap,?_⟩
  intro j hj
  refine (fr j hj).trans (same j ?_)
  unfold held live fixed at hj
  omega

end MSSC.RAM.Flow.BundleK
