import MSSC.PackArguments
import MSSC.PackCyclicCall
import MSSC.PackScaledCall

/-! Interface to one fixed tensor call. Stream words use the ordinary
suffix below the arithmetic key. The original binary suffix argument
has width zero. -/
namespace MSSC.Edition2.CyclicBank
open RAM RAM.Flow Kron RAM.Flow.BankK

structure Task (a b : Nat) where
  m : Nat
  d : Nat
  e : Nat
  x : Nat
  y : Nat
  base : Nat
  A : Nat
  B : Nat
  xs : List (Suffix.Record a m)
  ys : List (Suffix.Record b m)

variable {I : Type} {S : Scope I} {a b K W : Nat}

namespace Task
variable (t : Task a b)

def Q := 2^t.e
def V := 2^t.d*t.Q
def E := t.d+t.e
def D := t.xs.length+t.ys.length

theorem volume : t.V = 2^t.E := (Nat.pow_add ..).symm
theorem positive : 0 < t.V := t.volume.symm ▸ Nat.two_pow_pos _

def header (m : Mem) (K : Nat) :=
  install m () [(3,fun _ => 1),(4,fun _ => t.x),(5,fun _ => t.xs.length),
    (6,fun _ => t.y),(7,fun _ => t.ys.length),(24,fun _ => 0),(25,fun _ => 0),
    (29,fun _ => ↑(t.m/K+1:Nat)),(32,fun _ => 0),(40,fun _ => 0),(41,fun _ => 0),
    (42,fun _ => 0),(46,fun _ => t.V),(49,fun _ => t.base)]

theorem header_far (m : Mem) (K j : Nat) (high : 80 ≤ j) : t.header m K j = m j := by
  apply install_frame
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> omega

theorem header_fit (m : Mem) (ok : Data W (↑(t.m/K+1:Nat))) : Fit W (t.header m K) := by
  have zero : Data W 0 := by
    change 2 ≤ W
    unfold Data at ok
    omega
  exact ⟨zero,zero,zero,zero,zero,zero,ok⟩

end Task

structure Input (S : Scope I) (f : I → Task a b) : Prop where
  xs : Reads S (fun i => (f i).xs.length)
  ys : Reads S (fun i => (f i).ys.length)
  x : Reads S (fun i => (f i).x)
  y : Reads S (fun i => (f i).y)
  m : Reads S (fun i => (f i).m)
  V : Reads S (fun i => (f i).V)
  base : Reads S (fun i => (f i).base)

variable {f : I → Task a b}

def fields (f : I → Task a b) (K : Nat) : Args I :=
  [(3,fun _ => 1),(4,fun i => (f i).x),(5,fun i => (f i).xs.length),
    (6,fun i => (f i).y),(7,fun i => (f i).ys.length),(24,fun _ => 0),(25,fun _ => 0),
    (29,fun i => ↑((f i).m/K+1:Nat)),(32,fun _ => 0),(40,fun _ => 0),(41,fun _ => 0),
    (42,fun _ => 0),(46,fun i => (f i).V),(49,fun i => (f i).base)]

theorem Input.start (h : Input S f) (K : Nat) (room : ∀ i, 80 ≤ S.h i) :
    Write S (fun i => (f i).header (S.data i) K) (fun _ => 0) := by
  have u := (h.m.div (.const _ K)).add (.const _ 1)
  apply Write.install (fields f K)
  intro p hp
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨?_,fun i => by have := room i; simp only; omega⟩
  all_goals first | exact h.x | exact h.y | exact h.xs | exact h.ys | exact h.base | exact h.V | exact u | exact Read.literal _ _

end MSSC.Edition2.CyclicBank
