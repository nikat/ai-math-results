import SerialTag32.EcoPath

/-! The two temporary ends permit a left-to-right comparison while
the outgoing byte must be known before the current arrival. -/
namespace SerialTag32
namespace Eco
open Source Sorting
variable {m : Nat}

def bubble (x : Row) : Rows → Rows
  | [] => [x]
  | y::ys => low x y :: bubble (high x y) ys

def tally (a : Stats) (x : Row) : Rows → Stats
  | [] => a
  | y::ys => tally (note a x y) (high x y) ys

def flagsOf (x : Row) (xs : Rows) := tally (status x) x xs

theorem sortTail (p : Program (m+1)) (i : Fin (m+1)) (q : Sym) (x : Row)
    (a : Stats) (xs : Rows) :
    Pass p (i,.pair q x a) (stream xs ++ stop) (send q ++ data (bubble x xs))
      (i,.check (tally a x xs)) := by
  induction xs generalizing q x a with
  | nil =>
    have last : Pass p (i,.tail x a) stop (byte x) (i,.check a) :=
      single stop_ok (byte_ok _) rfl rfl
    exact .cons stop_ok (send_ok _) rfl (q := (i,.tail x a)) rfl
      (by simpa [bubble,tally] using last)
  | cons y ys ih =>
    rw [stream,data_cons,List.append_assoc,List.append_assoc,bubble,data_cons,tally]
    apply Pass.cons (byte_ok y) (send_ok _) rfl
      (q := (i,.pair (some (low x y)) (high x y) (note a x y)))
    · simp [tick,unpack_byte,next]
    · simpa only [send,stream,List.append_assoc] using
        ih (some (low x y)) (high x y) (note a x y)

theorem sortPass (p : Program (m+1)) (i : Fin (m+1)) (x : Row) (xs : Rows) :
    Pass p (i,.sort) (stream (x::xs) ++ stop) (stop ++ (stop ++ data (bubble x xs)))
      (i,.check (flagsOf x xs)) := by
  rw [stream,data_cons,List.append_assoc,List.append_assoc]
  exact .cons (byte_ok x) stop_ok rfl (q := (i,.pair none x (status x)))
    (by simp [tick,unpack_byte,next]) (by simpa only [send,stream,List.append_assoc,flagsOf] using sortTail p i none x (status x) xs)

def mark (x : Row) : Option Unit := if x.2 then some () else none
def codes (xs : Rows) := xs.map Prod.fst
def marks (xs : Rows) := xs.map mark

theorem sweep_pair {α : Type} (a b : Option α) (xs : List (Option α)) :
    Sorting.sweep (a :: b :: xs) =
      (if a.isSome && b.isNone then b else a) ::
        Sorting.sweep ((if a.isSome && b.isNone then a else b) :: xs) := by
  cases a <;> cases b <;> rfl

theorem bubble_codes (x : Row) (xs : Rows) :
    codes (bubble x xs) = Sorting.sweep (codes (x::xs)) := by
  induction xs generalizing x with
  | nil => cases x with | mk a b => cases a <;> rfl
  | cons y ys ih =>
    change (low x y).1 :: codes (bubble (high x y) ys) = Sorting.sweep (x.1 :: y.1 :: codes ys)
    rw [ih,sweep_pair x.1 y.1]
    rfl

theorem bubble_marks (x : Row) (xs : Rows) :
    marks (bubble x xs) = Sorting.sweep (marks (x::xs)) := by
  induction xs generalizing x with
  | nil => obtain ⟨a,f⟩ := x; cases f <;> rfl
  | cons y ys ih =>
    change mark (low x y) :: marks (bubble (high x y) ys) = Sorting.sweep (mark x :: mark y :: marks ys)
    rw [ih,sweep_pair (mark x) (mark y)]
    obtain ⟨a,f⟩ := x
    obtain ⟨b,g⟩ := y
    cases f <;> cases g <;> rfl

def load (xs : Rows) := contents (codes xs)
def weight (xs : Rows) := (contents (marks xs)).length
def fuel (xs : Rows) := max (depth (codes xs)) (depth (marks xs))

theorem bubble_effect (x : Row) (xs : Rows) :
    let ys := bubble x xs
    ys.length = (x::xs).length ∧ load ys = load (x::xs) ∧
    weight ys = weight (x::xs) ∧ fuel ys = fuel (x::xs)-1 := by
  have a := pass (codes (x::xs))
  have b := pass (marks (x::xs))
  have c := count (codes (bubble x xs))
  have d := count (codes (x::xs))
  rw [bubble_codes,a.1,a.2.1,← bubble_codes] at c
  have e : (bubble x xs).length = (x::xs).length := by
    have eq := c.symm.trans d
    simpa [codes] using eq
  refine ⟨e,by rw [load,bubble_codes,a.1];rfl,by rw [weight,bubble_marks,b.1];rfl,?_⟩
  rw [fuel,bubble_codes,bubble_marks,a.2.2,b.2.2,fuel]
  omega

end Eco
end SerialTag32
