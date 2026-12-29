import HeapBounds.RollBasis
import HeapBounds.HistLaw
import HeapBounds.SmallIndex

/-! Split a histogram into direct pairs and released guards. For an
unexposed pair both orders receive the same weight. The proof also
handles a pending child when it occurs in a histogram. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


open Serial.Hist (eval)
open HeapBounds.Truncation.Concrete.Count.Roll.Small (index unrank)
abbrev Kernel := X → X → ℝ

def share (r : Bool) (w : Kernel) : S31 → ℝ
  | .inl (.d x y) => if r then 0 else w x y
  | .inr (.u x y) => if r then 0 else sym w x y
  | .inr (.q p y) => if r then 0 else (opening p).eval (fun x => sym w x y)
  | .inl (.e b x y) =>
    if r then (release fifteen b x).eval (fun z => orient b w z y) else 0

def guardOnly (f : S31 → ℝ) (m : ℕ) : S31 → ℝ
  | .inl (.e b x y) => gate31 f m b x y
  | .inl (.d _ _) | .inr (.u _ _) | .inr (.q _ _) => 0

theorem split (f : S31 → ℝ) (m : ℕ) (x : S31) :
    Serial.advance f (m+1) x = share false (direct31 f m) x + guardOnly f m x := by
  rw [advance_eq]
  rcases x with (⟨x,y⟩|⟨b,x,y⟩)|(⟨x,y⟩|⟨p,y⟩)
  · simp only [guardOnly,add_zero]
    rfl
  · rw [share,ite_eq_right (by decide),zero_add]
    rfl
  · simp only [guardOnly,add_zero]
    rfl
  · simp only [guardOnly,add_zero]
    exact deferred (a := fifteen) (by decide) f m p y

theorem guard_step (f : S31 → ℝ) (m : ℕ) (x : S31) :
    guardOnly f (m+1) x =
      (2 * guardOnly f m x + 29 * share true (direct31 f m) x)/31 := by
  rcases x with (⟨x,y⟩|⟨b,x,y⟩)|(⟨x,y⟩|⟨p,y⟩)
  · simp [guardOnly,share]
  · rw [guardOnly,guardOnly,share,ite_eq_left (by decide)]
    have h := gate_step (a := fifteen) (by decide) f law15 m b x y
    change gate31 f (m+1) b x y = stay 15 (gate31 f m b x y) _ at h
    rw [h]
    unfold stay Prob.combine Prob.reciprocal direct31
    push_cast
    ring
  · simp [guardOnly,share]
  · simp [guardOnly,share]

abbrev Slips := List (ℕ × ℕ × ℕ)
def bill (w : Kernel) : Slips → ℝ
  | [] => 0
  | (x,y,n)::s => n*w (unrank x) (unrank y) + bill w s

theorem append (w : Kernel) (s t : Slips) : bill w (s ++ t) = bill w s + bill w t := by
  induction s with
  | nil => simp [bill]
  | cons a s ih =>
    rcases a with ⟨x,y,n⟩
    simp only [List.cons_append,bill,ih,add_assoc]

def slip (x y : X) (n : ℕ) : Option Slips :=
  if index x < 240 ∧ index y < 240 then some [(index x,index y,n)] else none

theorem slip_ok (w : Kernel) (x y : X) (n : ℕ) (s : Slips) (e : slip x y n = some s) :
    bill w s = n*w x y := by
  unfold slip at e
  split at e
  · rename_i h
    cases e
    simp only [bill,Small.inverse _ h.1,Small.inverse _ h.2,add_zero]
  · contradiction

def two (x y : X) (n : ℕ) : Option Slips :=
  (Stake.Game.fair (Stake.Game.point (x,y)) (Stake.Game.point (y,x))).run
    (· ++ ·) (fun p => slip p.1 p.2) n

theorem two_ok (w : Kernel) (x y : X) (n : ℕ) (s : Slips) (e : two x y n = some s) :
    bill w s = n*sym w x y :=
  (Stake.Game.fair (Stake.Game.point (x,y)) (Stake.Game.point (y,x))).ok
    (bill w) (fun p => w p.1 p.2) (append w) (fun p => slip_ok w p.1 p.2) e

def releaseGame (b : Bool) (x : fifteen.Known) : Stake.Game (release fifteen b x) := by
  cases b
  · exact Stake.level15.K true x
  · exact Stake.level15.vacant true x

def cut : Bool → S31 → ℕ → Option Slips
  | false,.inl (.d x y),n => slip x y n
  | false,.inr (.u x y),n => two x y n
  | false,.inr (.q p y),n =>
      (Stake.level15.clear true p).run (· ++ ·) (fun x => two x y) n
  | true,.inl (.e b x y),n =>
      (releaseGame b x).run (· ++ ·) (fun z => if b then slip y z else slip z y) n
  | _,_,_ => some []

theorem cut_ok (w : Kernel) (r : Bool) (x : S31) (n : ℕ) (s : Slips)
    (e : cut r x n = some s) : bill w s = n * share r w x := by
  cases r <;> rcases x with (⟨x,y⟩|⟨b,x,y⟩)|(⟨x,y⟩|⟨p,y⟩)
  · exact slip_ok w x y n s e
  · cases e; simp [bill,share]
  · exact two_ok w x y n s e
  · exact (Stake.level15.clear true p).ok (bill w) (fun x => sym w x y)
      (append w) (fun x => two_ok w x y) e
  · cases e; simp [bill,share]
  · refine (releaseGame b x).ok (bill w) (fun z => orient b w z y) (append w) ?_ e
    intro z
    cases b
    · exact slip_ok w z y
    · exact slip_ok w y z
  · cases e; simp [bill,share]
  · cases e; simp [bill,share]

def stake : ℕ := 2*15*14*7*6*3*2

def prepare (r : Bool) : Serial.Hist.Rows → Option Slips
  | [] => some []
  | (x,n)::s =>
    match cut r x (stake*n), prepare r s with
    | some p, some q => some (p ++ q)
    | _, _ => none

theorem prepared (w : Kernel) (r : Bool) (a : Serial.Hist.Rows) {s : Slips}
    (e : prepare r a = some s) : bill w s = stake*eval (share r w) a := by
  induction a generalizing s with
  | nil => cases e; simp [bill,Serial.Hist.eval]
  | cons a t ih =>
    rcases a with ⟨x,n⟩
    rw [prepare] at e
    split at e
    · rename_i p q hp hq
      cases e
      rw [append,cut_ok w r x _ _ hp,ih hq,Serial.Hist.eval]
      push_cast
      ring
    · contradiction

end
end HeapBounds.Truncation.Concrete.Count.Roll

