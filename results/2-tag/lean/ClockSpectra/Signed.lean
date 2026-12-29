import ClockSpectra.Physical
import ClockSpectra.PumpList
import ClockSpectra.LiftCheck

/-! Signed sections for AB,C,BAAB via fixed positive spellings. -/
namespace ClockSpectra.Exceptional
open Profile Window Pump
def triple : Triple := ([0,1],[2],[1,0,0,1])
def T := table triple
abbrev S := Fin 4
abbrev Word := List S
def pos : S → W
  | 0 => [0]
  | 1 => [2,1,0,1]
  | 2 => [1]
  | 3 => [0,1,0,2]
def inv : S → S
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
def turn : S → Bool
  | 0 | 1 => false
  | _ => true
def child : S → Bool → Word
  | 0, false => [0]
  | 0, true => [2]
  | 1, false => [1]
  | 1, true => [3]
  | 2, false => [1,3,1,3]
  | 3, true => [2,0,2,0]
  | _, _ => []
def spell (w : Word) := (w.flatMap pos).flatMap T
def inverse (w : Word) := w.reverse.map inv

def nodes : List W := [
  [1,0,0,1,2,0,1,2,0,1],
  [0,1,1,0,0,1,2,0,1,2],
  [2,0,1,2,0,1,1,0,0,1],
  [0,1,2,0,1,1,0,0,1,2],
  [2,0,1,1,0,0,1,2,0,1],
  [2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1],
  [],
  [1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1],
  [1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1],
  [0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2],
  [2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1],
  [0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2],
  [2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1],
  [0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2],
  [2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1],
  [1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1],
  [0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2],
  [0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2],
  [2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1],
  [1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1],
  [0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2],
  [0,1,2,0,1,1,0,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,2,0,1,1,0,0,1,2,0,1,2,0,1,1,0,0,1,2]]
def graph : Pump.Graph := nodes.map (fun w => (w,false,nul))
set_option maxHeartbeats 6000000 in
theorem closed : Pump.closed T graph = true := by decide +kernel

theorem zeroMask : read (false,nul) = zero := by
  funext n
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 => simp [Window.read,nul,zero]

theorem rel {w} (h : w ∈ nodes) : Realizes T w zero := by
  rw [←zeroMask]
  exact witness closed (List.mem_map.mpr ⟨w,h,rfl⟩)

theorem pairs : ∀ i : S, spell [i] ++ spell [inv i] ∈ nodes := by decide +kernel
theorem law : ∀ (i : S) (x : Bool), parity (spell [i]) = turn i ∧
    sweep T x (spell [i]) ++ spell (inverse (child i x)) ∈ nodes ∧
    spell (inverse (child i x)) ++ spell (child i x) ∈ nodes := by decide +kernel

def applyW (w : Word) := feed T (spell w)
theorem join (u v : Word) (p) : applyW (u++v) p = applyW v (applyW u p) := by
  simp only [applyW,spell,List.flatMap_append,feed_join]
theorem nil (p) : applyW [] p = p := Lift.feed_zero (realizes_nil T) _

theorem cat (i : S) (w : Word) (p) : applyW (i::w) p = applyW w (applyW [i] p) :=
  join [i] w p

theorem next (i : S) (x : Bool) (p) :
    applyW [i] (x::p) = (x ^^ turn i) :: applyW (child i x) p := by
  obtain ⟨h,a,b⟩ := law i x
  have ha := Lift.feed_zero (rel a) p
  have hb := Lift.feed_zero (rel b) (feed T (sweep T x (spell [i])) p)
  rw [feed_join] at ha
  rw [feed_join,ha] at hb
  unfold applyW
  rw [feed,h,hb]

def push (i : S) : Word → Word
  | [] => [i]
  | j::w => if inv i = j then w else i::j::w
theorem push_ok (i : S) (w : Word) (p) : applyW (push i w) p = applyW (i::w) p := by
  cases w with
  | nil => rfl
  | cons j w =>
    rw [push]
    split
    next h =>
      subst j
      have he := Lift.feed_zero (rel (pairs i)) p
      rw [feed_join] at he
      rw [cat,cat]
      exact congrArg (applyW w) he.symm
    next => rfl

def red : Word → Word
  | [] => []
  | i::w => push i (red w)
theorem red_ok (w : Word) (p) : applyW (red w) p = applyW w p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => rw [red,push_ok,cat,ih,←cat]

def sec : Word → Bool → Bool × Word
  | [], x => (x,[])
  | i::w, x =>
    let q := sec w (x ^^ turn i)
    (q.1,child i x ++ q.2)
theorem sec_ok (w : Word) (x : Bool) (p) :
    applyW w (x::p) = (sec w x).1 :: applyW (red (sec w x).2) p := by
  rw [red_ok]
  induction w generalizing x p with
  | nil => rw [nil];simp [sec,nil]
  | cons i w ih =>
    rw [cat,next,ih]
    simp only [sec,join]

def check : Nat → Word → Bool
  | 0, w => w.isEmpty
  | n+1, w => [false,true].all fun x =>
    let y := sec w x
    y.1 == x && check n (red y.2)

theorem correct {n w} (h : check n w = true) (p) : applyW w p = p := by
  induction n generalizing w p with
  | zero =>
    simp [check] at h
    subst w;exact nil p
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons x p =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x (by cases x <;> simp))
      rw [sec_ok,beq_iff_eq.mp a,ih b]

end ClockSpectra.Exceptional
