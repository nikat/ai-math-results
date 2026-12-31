import MSSC.DonorCore

/-! Each read request stores four natural numbers. The signed target
and the count are annotations of the proof, absent from the tape. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {H W V a b n r : Nat} {m t : Mem}

structure Request where
  row : Nat
  addr : Nat
  weight : Nat
  dst : Nat
  target : Int
  count : Nat

variable (e : Request) (xs : List Request)

def Request.words := [e.row,e.addr,e.weight,e.dst]
def tape := xs.flatMap Request.words
def Request.value := e.weight*e.count
def owed (k : Nat) := (xs.map fun e => if k = e.dst then e.value else 0).sum
def Request.ptr (b : Nat) (pos : 0 < V) := b+(e.row*V+(Cyclic.key pos e.target).val)

theorem tape_length : (tape xs).length = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tape,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm x.words.length]
    exact congrArg (· + 4) ih

theorem owed_cons (k : Nat) :
    owed (e::xs) k = (if k = e.dst then e.value else 0) + owed xs k := rfl

theorem owed_absent (k : Nat) (away : ∀ x ∈ xs, k ≠ x.dst) : owed xs k = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [owed_cons,ite_eq_right (away _ List.mem_cons_self),ih (fun _ h =>
      away _ (List.mem_cons_of_mem _ h)),Nat.zero_add]

variable {e xs} {pos : 0 < V}

def safe (j : Nat) := (j < 11 ∨ 19 < j) ∧ j ≠ 24 ∧ j ≠ 25

instance (j : Nat) : Decidable (safe j) := by unfold safe; infer_instance

structure Ready (H W b : Nat) (pos : 0 < V) (m : Mem) (e : Request) : Prop where
  row : Data W (e.row : Int)
  weight : Data W (e.weight : Int)
  dst : Addr H W e.dst
  addr : Addr H W e.addr
  ptr : Addr H W (e.ptr b pos)
  high : 80 ≤ e.dst
  read : 80 ≤ e.addr
  bank : 80 ≤ e.ptr b pos
  target : m e.addr = e.target
  output : m (e.ptr b pos) = e.count
  word : Data W e.target
  div : Data W (e.target / ↑V)
  mul : Data W (e.target / ↑V * ↑V)
  count : Data W (e.count : Int)

theorem Ready.change (rd : Ready H W b pos m e)
    (first : t e.addr = m e.addr) (second : t (e.ptr b pos) = m (e.ptr b pos)) :
    Ready H W b pos t e :=
  { rd with target := first.trans rd.target, output := second.trans rd.output }

def Enough (W : Nat) (m : Mem) (xs : List Request) :=
  ∀ e ∈ xs, ∃ v : Nat, m e.dst = v ∧ Data W (↑(v+owed xs e.dst : Nat))

def Apart (a b : Nat) (pos : 0 < V) (xs : List Request) :=
  ∀ x ∈ xs, (x.dst < a ∨ a+4*xs.length ≤ x.dst) ∧
    ∀ y ∈ xs, y.addr ≠ x.dst ∧ y.ptr b pos ≠ x.dst

theorem Apart.tail (ok : Apart a b pos (e::xs)) : Apart (a+4) b pos xs := by
  intro x hx
  obtain ⟨away,miss⟩ := ok x (List.mem_cons_of_mem _ hx)
  rw [List.length_cons] at away
  exact ⟨by omega,fun y hy => miss y (List.mem_cons_of_mem _ hy)⟩

theorem Enough.tail (ok : Enough W m (e::xs))
    (step : ∀ x ∈ xs, t x.dst = m x.dst + ↑(if x.dst = e.dst then e.value else 0 : Nat)) :
    Enough W t xs := by
  intro x hx
  obtain ⟨v,acc,range⟩ := ok x (List.mem_cons_of_mem _ hx)
  rw [owed_cons,←Nat.add_assoc] at range
  exact ⟨_,by rw [step x hx,acc,Int.natCast_add],range⟩

end MSSC.RAM.Flow.CollectK
