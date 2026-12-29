import HeapBounds.ExactEndpoints

/-!
# Identical endpoint obligations

Group both signed ledgers by the full specification of the endpoint.
Two visits at different sources are kept distinct, even when they have
the same visit word and the same printed price.
-/
namespace HeapBounds.Truncation.Concrete.Count.Unique
open TermCheck.Payload TermCheck.PrefixData Boundary Execute
set_option maxRecDepth 50000
set_option maxHeartbeats 2200000
set_option Elab.async false

deriving instance DecidableEq for Source
deriving instance DecidableEq for Guard.Letter
deriving instance DecidableEq for Slice

structure Demand where
  source : Source
  word : Guard.Word
  expected : Slice
  deriving DecidableEq

def pair : Ticket → Block → List Demand
  | .edge i w _, .edge _ _ x y => [⟨i,w,x⟩,⟨i,w.dropLast,y⟩]
  | _, _ => []

def collect : List Ticket → List Block → List Demand
  | t::ts,b::bs => pair t b ++ collect ts bs
  | _,_ => []

def merges := tickets (g6Lines ++ g7Lines ++ g8Lines)
def visits := tickets (j6Lines ++ j7Lines ++ j8Lines)
def all := collect merges mergesBlocks ++ collect visits firstBlocks
def distinct := all.dedup

theorem counts :
    merges.length = mergesBlocks.length ∧ visits.length = firstBlocks.length :=
  by decide +kernel

noncomputable section
def test (r : Demand) := agree (entry r.source r.word).part r.expected
def pending := distinct.all test

theorem pair_check (t : Ticket) (b : Block) :
    (pair t b).all test = atTicket t b := by
  cases t <;> cases b <;> simp [pair,test,atTicket]

theorem collect_check {a : List Ticket} {b : List Block} (h : a.length = b.length) :
    (collect a b).all test = allTickets a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [collect,allTickets]
  | cons t a ih =>
    cases b with
    | nil => contradiction
    | cons x b =>
      rw [collect,List.all_append,pair_check,ih (Nat.succ.inj h),allTickets]

theorem two : pending = true ↔ mergesCheck = true ∧ visitsCheck = true := by
  have d : pending = true ↔ all.all test = true := by
    simp only [pending,distinct,List.all_eq_true,List.mem_dedup]
  rw [d,all,List.all_append,collect_check counts.1,collect_check counts.2,Bool.and_eq_true]
  rfl

end
end HeapBounds.Truncation.Concrete.Count.Unique

#print axioms HeapBounds.Truncation.Concrete.Count.Unique.two
