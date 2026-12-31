import MSSC.PackEvidenceRead

/-! Accumulate both ways of obtaining the digit sum one in the
same output buffer. The digit sum zero uses one increment. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering

variable {g : Nat} {I : Type} {S : Scope I} {q : I → Tape g}
    {start : Nat} {reserve duration : Nat → Nat} {dest : I → Nat}

structure Job where
  role : Roles
  bit : Nat
  bound : bit < 2

def collects (x : Tape g) (a : Job) (j : Nat) :=
  Found x a.role j (payload x a.role a.bit)

theorem Bank.channel (bank : Bank start reserve duration)
    (h : Live S q) (large : ∀ i, start ≤ (q i).n) (pos : ∀ i, 0 < (q i).n)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (room : ∀ i, S.h i + reserve (q i).n ≤ dest i)
    (r : Roles) (e d : Nat) :
    ∃ f, Increment S dest (fun i => 2^(q i).n) (fun i => duration (q i).n) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔ Found (q i) r j (channel (q i) r e d)) := by
  obtain ⟨x,y,z⟩ := sources r e d h
  obtain ⟨f,act,pr⟩ := bank large pos h.dim h.nSize (leg r) x y z
    (h.bits.add (.const _ 1)) (h.bSize.add (.const _ 1)) (fun _ => Nat.succ_pos _)
    (fun i => admissible (q i) r e d) base addr reg zero room
  exact ⟨f,act,fun i j => ⟨(pr i j).1,(pr i j).2.trans (ordered_iff ..)⟩⟩

theorem Bank.job (bank : Bank start reserve duration)
    (h : Live S q) (large : ∀ i, start ≤ (q i).n) (pos : ∀ i, 0 < (q i).n)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (room : ∀ i, S.h i + reserve (q i).n ≤ dest i)
    (a : Job) :
    ∃ f, Increment S dest (fun i => 2^(q i).n) (fun i => 2*duration (q i).n) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔ collects (q i) a j) := by
  have run := bank.channel h large pos base addr reg zero room a.role
  by_cases e : a.bit = 0
  · obtain ⟨f,act,ok⟩ := run 0 0
    refine ⟨f,act.mono (fun i => by omega),?_⟩
    intro i j
    rw [collects,split_payload _ _ _ _ a.bound,ite_eq_left e]
    exact ok i j
  · obtain ⟨f,left,p⟩ := run 1 0
    obtain ⟨u,right,v⟩ := run 0 1
    refine ⟨_,(left.add right).mono (fun i => by omega),?_⟩
    intro i j
    have x := (p i j).1
    have y := (v i j).1
    rw [collects,split_payload _ _ _ _ a.bound,ite_eq_right e,← (p i j).2,← (v i j).2]
    omega

end MSSC.Edition2.Evidence
