import MSSC.FlowRepeat

/-!
One in-place scatter pass. Register 2 holds zero, 3 holds one, 4 is
the remaining pair count and 5 points to a sequence of (address, delta)
pairs. Registers 6 through 8 are scratch. An address may recur. The
caller must arrange that no output overwrites the unread input stream.
-/
namespace MSSC.RAM.Flow
namespace Scatter

def body : Cmd :=
  .seq (.op (.load 6 5))
  (.seq (.op (.add 5 5 3))
  (.seq (.op (.load 7 5))
  (.seq (.op (.add 5 5 3))
  (.seq (.op (.load 8 6))
  (.seq (.op (.add 8 8 7))
  (.seq (.op (.store 6 8))
        (.op (.sub 4 4 3))))))))

def code : Cmd := .loop 4 2 body

theorem emission : code.emit 0 =
    [.jumpLE 4 10,.load 6 5,.add 5 5 3,.load 7 5,.add 5 5 3,
      .load 8 6,.add 8 8 7,.store 6 8,.sub 4 4 3,.jumpLE 2 0] := by
  rfl

abbrev Entry := Nat × Int

structure Header (m : Mem) (n ptr : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  count : m 4 = n
  cursor : m 5 = ptr

def Stream (m : Mem) (ptr : Nat) : List Entry → Prop
  | [] => True
  | (j,c)::xs => m ptr = j ∧ m (ptr+1) = c ∧ Stream m (ptr+2) xs

def increments (j : Nat) : List Entry → Int
  | [] => 0
  | (i,c)::xs => (if j = i then c else 0) + increments j xs

variable {H W n ptr dst : Nat} {m : Mem} {c : Int}

def updated (m : Mem) (n ptr dst : Nat) (c : Int) :=
  write (write (write (write (write (write (write (write m 6 dst) 5 ((ptr+1 : Nat) : Int)) 7 c)
    5 ((ptr+2 : Nat) : Int))
    8 (m dst)) 8 (m dst+c)) dst (m dst+c)) 4 n

theorem updated_header (h : Header m (n+1) ptr) (far : 8 < dst) (c : Int) :
    Header (updated m n ptr dst c) n (ptr+2) := by
  have two : 2 ≠ dst := by omega
  have three : 3 ≠ dst := by omega
  have five : 5 ≠ dst := by omega
  exact ⟨by simp [updated,write,two,h.zero],by simp [updated,write,three,h.one],
    by simp [updated,write],by simp [updated,write,five]⟩

theorem updated_cell (m : Mem) (n ptr dst : Nat) (c : Int) (j : Nat) (far : 8 < j) :
    updated m n ptr dst c j = m j + (if j = dst then c else 0) := by
  have h₄ : j ≠ 4 := by omega
  have h₅ : j ≠ 5 := by omega
  have h₆ : j ≠ 6 := by omega
  have h₇ : j ≠ 7 := by omega
  have h₈ : j ≠ 8 := by omega
  by_cases eq : j = dst
  · subst j
    simp [updated,write,h₄]
  · simp [updated,write,h₄,h₅,h₆,h₇,h₈,eq]

theorem stream_congr {m t : Mem} (xs : List Entry) (ptr : Nat)
    (same : ∀ i, ptr ≤ i → t i = m i) (read : Stream m ptr xs) :
    Stream t ptr xs := by
  induction xs generalizing ptr with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨j,c⟩ := a
    rw [Stream] at read ⊢
    rw [same ptr (Nat.le_refl _),same (ptr+1) (by omega)]
    exact ⟨read.1,read.2.1,ih _ (fun i hi => same i (by omega)) read.2.2⟩

theorem stream_next {xs : List Entry} (read : Stream m ptr ((dst,c)::xs))
    (far : 8 < dst) (lo : dst < ptr) (n : Nat) :
    Stream (updated m n ptr dst c) (ptr+2) xs := by
  rw [Stream] at read
  refine stream_congr xs (ptr+2) ?_ read.2.2
  intro i hi
  rw [updated_cell _ _ _ _ _ _ (by omega),ite_eq_right (by omega),Int.add_zero]

end Scatter
end MSSC.RAM.Flow
