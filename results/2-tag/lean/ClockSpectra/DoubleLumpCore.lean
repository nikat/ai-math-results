import ClockSpectra.Mixed
import ClockSpectra.PeriodThird

/-!
Physical frames for simultaneous lumps. A frame consists of two blocks
of production indices. We leave the copying index 2 unchanged.
-/
namespace ClockSpectra.DoubleLump
open Profile

abbrev W := List (Fin 3)
abbrev Frame := Bool → W
abbrev Vec := Bool → Nat

def C (n : Nat) : W := List.replicate n 2
def expand (P : Rules) (w : W) := w.flatMap P
def child (P : Rules) (x : Bool) (w : W) := stripe x (expand P w)
def root (P : Rules) (w : W) := parity (expand P w)
def H (P : Rules) (f : Frame) (i : Bool) := (expand P (f i)).length
def E (P : Rules) (f : Frame) (i : Bool) := H P f i - (f i).length

theorem expand_add (P : Rules) (w v : W) : expand P (w++v) = expand P w ++ expand P v :=
  List.flatMap_append
theorem child_add (P : Rules) (x : Bool) (w v : W) :
    child P x (w++v)=child P x w ++ child P (x ^^ root P w) v := by
  rw [child,expand_add,Trace.stripe_append];rfl
theorem root_add (P : Rules) (w v : W) :
    root P (w++v)=(root P w ^^ root P v) := by rw [root,expand_add,parity_append];rfl

variable {P : Rules} {f g : Frame} {w v : W} {n m : Nat} {i : Bool}

@[simp] theorem C_len (n) : (C n).length=n := List.length_replicate
@[simp] theorem C_add (n m) : C n ++ C m = C (n+m) := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [show C (n+1)=2::C n from List.replicate_succ ..,List.cons_append,ih,Nat.succ_add]
    exact (List.replicate_succ ..).symm

theorem expand_C (hp : P 2=[2]) (n) : expand P (C n) = C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show C (n+1)=C n ++ C 1 from (C_add ..).symm,expand_add,ih]
    simp [C,expand,hp]

theorem stripe_C (x : Bool) (n) : stripe x (C n) = C ((n+(!x).toNat)/2) := by
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih =>
    rw [show C (n+1)=2::C n from List.replicate_succ ..]
    cases x
    · rw [stripe,ite_eq_right (by decide),ih]
      rw [show (n.succ+(!false).toNat)/2=(n+(!true).toNat)/2+1 by simp;omega]
      exact (List.replicate_succ ..).symm
    · rw [stripe,ite_eq_left rfl,ih]
      rfl
theorem child_C (hp : P 2=[2]) (x : Bool) (n) :
    child P x (C n)=C ((n+(!x).toNat)/2) := by rw [child,expand_C hp,stripe_C]

theorem child_size (P : Rules) (w : W) (x : Bool) :
    2*(child P x w).length+(x ^^ root P w |>.not).toNat =
      (expand P w).length+(!x).toNat := by
  have he := stripe_lengths (expand P w)
  cases hz : root P w <;> cases x <;> simp [child] <;>
    simp [root,parity] at hz <;> omega

def core (w : W) (m : Nat) := w++C m++w
def pad (l : Nat) (w : W) (u : Nat) := C l++w++C u

structure Valid (P : Rules) (f : Frame) : Prop where
  copy : P 2=[2]
  positive : ∀ i, (f i).length < H P f i
  nonempty : ∀ i, 0 < (f i).length

structure Lump (P : Rules) (f : Frame) (i : Bool) (m : Nat) : Prop where
  data : ∃ z l u v, child P z (f i)=pad l (core (f (!i)) m) u ∧
    child P (!z) (f i)=C v

def Split (P : Rules) (f : Frame) (i : Bool) : Prop :=
  ∀ x, ∃ l u, child P x (f i)=pad l (f (!i)) u

def D (P : Rules) (f : Frame) (a : Vec) (i : Bool) := a i + H P f (!i)
def next (f : Frame) (a : Vec) : Frame := fun i => core (f (!i)) (a i)

theorem Valid.eq (h : Valid P f) (i : Bool) :
    H P f i = (f i).length + E P f i := by have := h.positive i;unfold E;omega

theorem Valid.epos (h : Valid P f) (i : Bool) : 0 < E P f i :=
  Nat.sub_pos_of_lt (h.positive i)

theorem next_len (f : Frame) (a : Vec) (i) :
    (next f a i).length=2*(f (!i)).length+a i := by
  simp [next,core];omega

theorem next_H (hp : P 2=[2]) (f : Frame) (a : Vec) (i) :
    H P (next f a) i=2*H P f (!i)+a i := by
  simp only [H,next,core,expand_add,expand_C hp,List.length_append,C_len];omega

theorem Valid.next (h : Valid P f) (a : Vec) : Valid P (DoubleLump.next f a) := by
  refine ⟨h.copy,?_,?_⟩
  · intro i;rw [next_len,next_H h.copy];have := h.positive (!i);omega
  · intro i;rw [next_len];have := h.nonempty (!i);omega

theorem next_E (hp : P 2=[2]) (f : Frame) (a : Vec) (i) :
    E P (next f a) i=2*E P f (!i) := by
  rw [E,next_len,next_H hp,E];omega

end ClockSpectra.DoubleLump
