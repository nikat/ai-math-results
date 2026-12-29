import ClockSpectra.Interleaving
import ClockSpectra.Classification

/-!
# Two effective production tokens and a designated eraser

Deleting occurrences of index 2 in a selected stripe preserves its full
physical expansion. Consequently the root flip and the two ordered lists
of productive indices determine every history of every production product.
-/

namespace ClockSpectra.Profile
open Window

abbrev Rules := Table (Fin 3)
abbrev Word := List Bool

structure Row where
  root : Bool
  l : Word
  r : Word
  deriving BEq, DecidableEq, Repr

structure Pair where
  a : Row
  b : Row
  deriving BEq, DecidableEq, Repr

def idx (x : Bool) : Fin 3 := if x then 1 else 0

def trim (w : List (Fin 3)) : Word :=
  w.filterMap (fun i => if i = 2 then none else some (decide (i = 1)))

def row (w : List (Fin 3)) : Row := ⟨parity w,trim (stripe false w),trim (stripe true w)⟩
def profile (P : Rules) : Pair := ⟨row (P 0),row (P 1)⟩
def Pair.get (g : Pair) (i : Bool) := if i then g.b else g.a
def Row.child (r : Row) (x : Bool) := if x then r.r else r.l
def expand (P : Rules) (w : Word) := w.flatMap (fun x => P (idx x))

def root (g : Pair) : Word → Bool
  | [] => false
  | i :: w => (g.get i).root ^^ root g w

def child (g : Pair) (x : Bool) : Word → Word
  | [] => []
  | i :: w => (g.get i).child x ++ child g (x ^^ (g.get i).root) w

theorem trim_expand {P : Rules} (he : P 2 = []) (u : List (Fin 3)) :
    expand P (trim u) = u.flatMap P := by
  induction u with
  | nil => rfl
  | cons i w ih =>
    unfold expand trim idx at *
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [ih,he]

theorem proj (P : Rules) (i : Bool) : (profile P).get i = row (P (idx i)) := by
  cases i <;> rfl

theorem root_correct (P : Rules) (u : Word) : parity (expand P u) = root (profile P) u := by
  induction u with
  | nil => rfl
  | cons i w ih =>
    change parity (P (idx i) ++ expand P w) = _
    rw [parity_append, ih, root, proj]
    rfl

theorem child_correct {P : Rules} (he : P 2 = []) (x : Bool) (u : Word) :
    sweep P x (expand P u) = expand P (child (profile P) x u) := by
  induction u generalizing x with
  | nil => rfl
  | cons i w ih =>
    change sweep P x (P (idx i) ++ expand P w) = _
    rw [sweep_append,ih,child,proj]
    have e : (row (P (idx i))).child x = trim (stripe x (P (idx i))) := by cases x <;> rfl
    rw [e,show ∀ a b, expand P (a ++ b) = expand P a ++ expand P b from
      fun a b => List.flatMap_append, trim_expand he,sweep_stripe]
    rfl

def tail (t : Tail) : Mask := shift (read (false,t))

theorem tail_next (t : Tail) : shift (tail t) = tail (next t) := by
  have e : read (false,next t) = prepend false (shift (tail t)) :=
    read_sample (stable_clear (stable_shift (stable_read (false,t))))
  exact (congrArg shift e).symm

theorem join (a : Bool) (t : Tail) : read (a,t) = prepend a (tail t) := by
  funext j
  match j with
  | 0 | 1 | 2 | j+3 => rfl

theorem length_expand (P : Rules) (w : Word) {m : Mask} (h : Realizes P (expand P w) m) :
    TokenLength P m w.length :=
  ⟨w.map idx,List.length_map _,by simpa [expand,List.flatMap_map, Function.comp_def] using h⟩

theorem expand_exists {P : Rules} (he : P 2 = []) {m : Mask} (h : ∃ n, TokenLength P m n) :
    ∃ w, Realizes P (expand P w) m := by
  obtain ⟨_,u,_,hu⟩ := h
  exact ⟨trim u,by rwa [trim_expand he]⟩

end ClockSpectra.Profile
