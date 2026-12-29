import HeapBounds.ExactPopulation

/-!
# The finite endpoint checks

This file turns the remaining price identifications into integer
equalities. The tests have no free price functions and no calls to a
numerical oracle. Their truth is separate from their soundness.
-/
namespace HeapBounds.Truncation.Concrete.Count.Execute
open TermCheck.PrefixData TermCheck.Payload Boundary
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def agree (p : Part) (q : Slice) : Bool :=
  decide (0 < q.den ∧ (p.num:ℤ)*q.den = q.num*p.den)

theorem match_value {x : ℝ} (v : Value x) (q : Slice) (h : agree v.part q) :
    x = q.real := by
  obtain ⟨pos,eq⟩ := of_decide_eq_true h
  rw [← v.valid,Part.val,Slice.real,div_eq_div_iff
    (by exact_mod_cast v.part.pos.ne') (by exact_mod_cast pos.ne')]
  exact_mod_cast eq

def plain (e : Call) : Bool :=
  agree (Costed.price fundamental (Concrete.letters e.word)).part e.first

def change (e : Call) : Bool :=
  if e.word = [] then true else
    agree (Costed.price (initial true) (Concrete.letters e.word)).part e.first &&
    agree (Costed.price (initial false) (Concrete.letters e.word)).part e.control

def atTicket : Ticket → Block → Bool
  | .edge i w _, .edge _ _ x y =>
    agree (entry i w).part x && agree (entry i w.dropLast).part y
  | _, _ => true

theorem ticket_sound (i : Ticket) (b : Block) (h : atTicket i b = true) :
    Unweighted charges i b := by
  cases i <;> cases b <;> try trivial
  next j w s u t x y =>
    obtain ⟨a,c⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨match_value (entry j w) x a,match_value (entry j w.dropLast) y c⟩

def allTickets : List Ticket → List Block → Bool
  | [],[] => true
  | t::ts,e::es => atTicket t e && allTickets ts es
  | _,_ => false

theorem tickets_sound {a : List Ticket} {b : List Block} (h : allTickets a b) :
    List.Forall₂ (Unweighted charges) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [allTickets]
  | cons i a ih =>
    cases b with
    | nil => contradiction
    | cons j b =>
      obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp h
      exact .cons (ticket_sound i j x) (ih y)

def ordinaryCheck := baseData5.all plain
def adaptiveCheck := adaptiveData5.all change
def mergesCheck := allTickets (tickets (g6Lines ++ g7Lines ++ g8Lines)) mergesBlocks
def visitsCheck := allTickets (tickets (j6Lines ++ j7Lines ++ j8Lines)) firstBlocks
def tested := ordinaryCheck && adaptiveCheck && mergesCheck && visitsCheck

theorem prices_of_checks (h : tested = true) : EndpointPrices := by
  rw [tested,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨base,alt⟩,m⟩,v⟩ := h
  refine ⟨?_,?_,tickets_sound m,tickets_sound v⟩
  · intro e he
    exact match_value (Costed.price fundamental (Concrete.letters e.word)) e.first
      (List.all_eq_true.mp base e he)
  · intro e he ne
    have both := List.all_eq_true.mp alt e he
    rw [change,ite_eq_right ne,Bool.and_eq_true] at both
    exact ⟨match_value (Costed.price (initial true) _) _ both.1,
      match_value (Costed.price (initial false) _) _ both.2⟩

end
end HeapBounds.Truncation.Concrete.Count.Execute

#print axioms HeapBounds.Truncation.Concrete.Count.Execute.prices_of_checks
