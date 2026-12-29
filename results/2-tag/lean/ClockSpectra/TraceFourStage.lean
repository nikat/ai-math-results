import ClockSpectra.Trace
import ClockSpectra.GeneralSameDefs

/-!
# A physical two-token representation of the one/four recursion

The two source blocks are indexed by 1 (X) and 0 (Y). The copier 2 is
fixed. The section of each block is a product in the same alphabet.
Lengths always refer to actual words in the original alphabet.
-/
namespace ClockSpectra.Trace.Four
abbrev Token := Fin 3
abbrev Rows := Token → Bool → Word
def weight (U : Rules) (w : Word) := (w.flatMap U).length

structure Stage (P : Rules) where
  u : Rules
  r : Rows
  a : Nat
  b : Nat
  pos : 0 < a + 4*b
  copy : u 2 = [2]
  section_eq : ∀ i x, sweep P x (u i) = (r i x).flatMap u
  countX : ∀ i, (r i false).count 1 + (r i true).count 1 = [i].count 0
  countY : ∀ i, (r i false).count 0 + (r i true).count 0 = 4 * [i].count 1
  size : ∀ i x, 2*weight u (r i x) + x.toNat =
    (u i).length + (x ^^ ClockSpectra.parity (u i)).toNat +
      2*a*(r i x).count 1 + 2*b*(r i x).count 0

variable {P : Rules}
namespace Stage

def sub (s : Stage P) (x : Bool) : Word → Word
  | [] => []
  | i::w => s.r i x ++ s.sub (x ^^ ClockSpectra.parity (s.u i)) w

def q (s : Stage P) (x : Bool) := (s.r 1 x).count 0
def visit (s : Stage P) (x y : Bool) := (s.sub y (s.r 1 x)).count 1

variable (s : Stage P)

theorem q_sum : s.q false + s.q true = 4 := s.countY 1

theorem noX {i : Token} (hi : i ≠ 0) (x : Bool) : (s.r i x).count 1 = 0 := by
  have h := s.countX i
  simp [hi] at h
  cases x <;> simp [h]

theorem noY {i : Token} (hi : i ≠ 1) (x : Bool) : (s.r i x).count 0 = 0 := by
  have h := s.countY i
  simp [hi] at h
  cases x <;> simp [h]

theorem sub_flat (w : Word) (x : Bool) :
    sweep P x (w.flatMap s.u) = (s.sub x w).flatMap s.u := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons,sweep_append,s.section_eq,ih,sub,List.flatMap_append]

theorem counts (w : Word) :
    (s.sub false w).count 1 + (s.sub true w).count 1 = w.count 0 ∧
    (s.sub false w).count 0 + (s.sub true w).count 0 = 4*w.count 1 := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    have hx := s.countX i
    have hy := s.countY i
    rw [List.count_cons,List.count_nil] at hx hy
    simp only [sub,List.count_append,List.count_cons]
    cases ClockSpectra.parity (s.u i) <;> simp only [Bool.xor_true,Bool.xor_false,
      Bool.not_false,Bool.not_true] <;> constructor <;> omega

theorem visit_sum (x : Bool) : s.visit x false + s.visit x true = s.q x :=
  (s.counts (s.r 1 x)).1

theorem zeroX {w : Word} (h : w.count 0 = 0) (x : Bool) : (s.sub x w).count 1 = 0 := by
  have := (s.counts w).1
  cases x <;> omega

theorem zeroY {w : Word} (h : w.count 1 = 0) (x : Bool) : (s.sub x w).count 0 = 0 := by
  have := (s.counts w).2
  cases x <;> omega

theorem sizes (w : Word) (x : Bool) :
    2*weight s.u (s.sub x w) + x.toNat = weight s.u w +
      (x ^^ ClockSpectra.parity (w.flatMap s.u)).toNat +
      2*s.a*(s.sub x w).count 1 + 2*s.b*(s.sub x w).count 0 := by
  induction w generalizing x with
  | nil => simp [weight,sub]
  | cons i w ih =>
    have h := s.size i x
    specialize ih (x ^^ ClockSpectra.parity (s.u i))
    unfold weight at *
    rw [sub,List.flatMap_append,List.length_append,List.count_append,List.count_append,
      Nat.mul_add (2*s.a),Nat.mul_add (2*s.b),List.flatMap_cons,List.length_append,
      parity_append,←Bool.xor_assoc]
    omega

def Good (s : Stage P) (w : Word) := Realizes P (w.flatMap s.u) zero
def Odd (s : Stage P) := ∃ w : Word, s.Good w ∧ w.count 1 % 2 = 1

variable {s} {w : Word}

theorem Good.step (h : s.Good w) (x : Bool) : s.Good (s.sub x w) := by
  unfold Good
  rw [←s.sub_flat]
  exact realizes_step h x

theorem Good.balance (h : s.Good w) (x : Bool) :
    2*weight s.u (s.sub x w) = weight s.u w +
      2*s.a*(s.sub x w).count 1 + 2*s.b*(s.sub x w).count 0 := by
  have hp : ClockSpectra.parity (w.flatMap s.u) = false := h.2 []
  have he := s.sizes w x
  rw [hp,Bool.xor_false] at he
  omega

end Stage

theorem stripe_size (w : Word) (x : Bool) :
    2*(stripe x w).length + x.toNat = w.length + (x ^^ ClockSpectra.parity w).toNat := by
  have he := stripe_lengths w
  cases hp : ClockSpectra.parity w <;> cases x <;> simp [ClockSpectra.parity] at hp <;> simp <;> omega

def initial (h : Pattern P) : Stage P where
  u := P
  r := fun i x => stripe x (P i)
  a := extraB P
  b := extraA P
  pos := by rw [h.right_extra]; omega
  copy := h.copy
  section_eq := fun _ _ => sweep_stripe ..
  countX := by
    intro i
    rw [Binary.count_stripe]
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
      simp [h.ab,h.bb,h.copy]
  countY := by
    intro i
    rw [Binary.count_stripe]
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
      simp [h.aa,h.ba,h.copy]
  size := by
    intro i x
    rw [weight,(expansions h _).2.2,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    have he := stripe_size (P i) x
    omega

end ClockSpectra.Trace.Four

