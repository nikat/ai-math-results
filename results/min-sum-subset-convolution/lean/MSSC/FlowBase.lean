import MSSC.Decoder

/-! Local contracts for finite RAM code. H and W bound every touched
address and every written value. A statement may increase both marks,
and control is always returned live. -/
namespace MSSC.RAM.Flow

abbrev Mem := Nat → Int

def write (m : Mem) (i : Nat) (x : Int) : Mem := fun j => if j = i then x else m j

@[simp] theorem write_same (m : Mem) (i : Nat) (x : Int) : write m i x i = x := by simp [write]
theorem write_other {i j : Nat} (ne : j ≠ i) (m : Mem) (x : Int) : write m i x j = m j :=
  ite_eq_right ne

structure Addr (H W i : Nat) : Prop where
  high : i+1 ≤ H
  width : i.log2+2 ≤ W

def Data (W : Nat) (x : Int) : Prop := x.natAbs.log2+2 ≤ W

structure At (H W pc : Nat) (m : Mem) (s : State) : Prop where
  live : s.halted = false
  pcEq : s.pc = pc
  memEq : s.mem = m
  high : s.high ≤ H
  width : s.width ≤ W

def Moves (H W : Nat) (p : Program) (pc : Nat) (m : Mem) (endPC : Nat) (t : Mem)
    (k : Nat) : Prop :=
  ∀ s : State, At H W pc m s → At H W endPC t (run p s k)

variable {H W pc j z k l : Nat} {p : Program} {m t u : Mem}

theorem run_split (p : Program) (s : State) (k l : Nat) :
    run p s (k+l) = run p (run p s k) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.add_succ,run,ih,run]

theorem Moves.refl : Moves H W p pc m pc m 0 := fun _ h => h

theorem Moves.trans (a : Moves H W p pc m j t k) (b : Moves H W p j t z u l) :
    Moves H W p pc m z u (k+l) := by
  intro s h
  rw [run_split]
  exact b _ (a s h)

theorem fetch {op : Op} (code : Contains p pc [op]) : p.getD pc .stop = op :=
  code 0 Nat.zero_lt_one

end MSSC.RAM.Flow
