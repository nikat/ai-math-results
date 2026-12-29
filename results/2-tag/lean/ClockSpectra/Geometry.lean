import ClockSpectra.GeneralReflect
import ClockSpectra.Reorder
import ClockSpectra.TerminalSimple

/-! Exhaustion of stripe placements for two upper copies and one lower copy. -/
namespace ClockSpectra.Geometry
open Opposite
abbrev Rules := ClockSpectra.Profile.Rules
abbrev Word := List (Fin 3)

def src (P : Rules) (x : Bool) := reduced 2 x (P 0)
def sink (P : Rules) (x : Bool) := reduced 2 x (P 1)
def ys (n : Nat) : Word := List.replicate n 1
def single (l u : Nat) : Word := ys l ++ 0 :: ys u
def double (l m u : Nat) : Word := ys l ++ 0 :: (ys m ++ 0 :: ys u)

def Lower (P : Rules) (s : Bool) :=
  ∀ x, sink P (s ^^ x) = if x then [1] else []

def Split (P : Rules) (s : Bool) (l u : Bool → Nat) :=
  ∀ x, src P (s ^^ x) = single (l x) (u x)

def Together (P : Rules) (s z : Bool) (l m u v : Nat) :=
  src P (s ^^ z) = double l m u ∧ src P (s ^^ (!z)) = ys v

theorem reduced_sweep {P : Rules} (he : P 2 = []) (w : Word) (x : Bool) :
    sweep P x w = (reduced 2 x w).flatMap P := by
  rw [sweep_stripe,reduced]
  generalize stripe x w = u
  induction u with
  | nil => rfl
  | cons i u ih =>
    by_cases hi : i = 2
    · simp [hi,he,ih]
    · simp [hi,ih]

theorem clean (x : Bool) (w : Word) : (2 : Fin 3) ∉ reduced 2 x w := by simp [reduced]

theorem total (w : Word) {i : Fin 3} (hi : i ≠ 2) (s : Bool) :
    (reduced 2 s w).count i + (reduced 2 (!s) w).count i = w.count i := by
  have eq (x) : (reduced 2 x w).count i = (stripe x w).count i := by
    unfold reduced
    generalize stripe x w = u
    induction u with
    | nil => rfl
    | cons j u ih =>
      by_cases h : j = 2
      · simp [h,Ne.symm hi,ih]
      · simp [h,ih,List.count_cons]
  rw [eq,eq]
  have h := Binary.count_stripe i w
  cases s <;> simp <;> omega

theorem pure {w : Word} (h : (2 : Fin 3) ∉ w) (ha : w.count 0 = 0) :
    w = ys (w.count 1) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · simp at ha
    · simp at ha
      rw [List.count_cons_self,ys,List.replicate_succ]
      exact congrArg (List.cons 1) (ih h.2 ha)

theorem splitFirst {w : Word} (h : (2 : Fin 3) ∉ w) {n : Nat} (ha : w.count 0 = n+1) :
    ∃ k t, w = ys k ++ 0 :: t ∧ (2 : Fin 3) ∉ t ∧ t.count 0 = n := by
  induction w with
  | nil => simp at ha
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨0,w,rfl,h.2,by simpa using ha⟩
    · obtain ⟨k,t,hk,ht,hn⟩ := ih h.2 (by simpa using ha)
      exact ⟨k+1,t,by rw [hk,ys,ys,List.replicate_succ];rfl,ht,hn⟩

theorem once {w : Word} (h : (2 : Fin 3) ∉ w) (ha : w.count 0 = 1) :
    ∃ l u, w = single l u := by
  obtain ⟨k,t,hk,ht,hn⟩ := splitFirst h ha
  exact ⟨k,t.count 1,by rw [hk,single,← pure ht hn]⟩

theorem twice {w : Word} (h : (2 : Fin 3) ∉ w) (ha : w.count 0 = 2) :
    ∃ l m u, w = double l m u := by
  obtain ⟨k,t,hk,ht,hn⟩ := splitFirst h ha
  obtain ⟨m,u,rfl⟩ := once ht hn
  exact ⟨k,m,u,hk⟩


def phase (P : Rules) : Bool := decide (1 ∈ sink P false)

theorem lower_form {P : Rules} (hl : 0 ∉ P 1) (hb : (P 1).count 1 = 1) :
    Lower P (phase P) := by
  have h (x) : sink P x = ys ((sink P x).count 1) := by
    apply pure (clean x (P 1))
    have ha := total (P 1) (i := 0) (by decide) x
    have hz : (P 1).count 0 = 0 := List.count_eq_zero_of_not_mem hl
    omega
  have hs : (sink P false).count 1 + (sink P true).count 1 = 1 :=
    (total _ (by decide) false).trans hb
  have em : phase P = true ↔ 0 < (sink P false).count 1 := by
    simp [phase,List.count_pos_iff]
  intro x
  cases he : phase P
  · have : (sink P false).count 1 = 0 := Nat.eq_zero_of_not_pos (fun ht => Bool.false_ne_true (he.symm.trans (em.mpr ht)))
    cases x <;> simp only [Bool.false_xor]
    · rw [h false,this]; rfl
    · rw [h true, show (sink P true).count 1 = 1 by omega]; rfl
  · have hp := em.mp he
    cases x <;> simp only [Bool.true_xor,Bool.not_false,Bool.not_true]
    · rw [h true,show (sink P true).count 1 = 0 by omega]; rfl
    · rw [h false,show (sink P false).count 1 = 1 by omega]; rfl

theorem forms {P : Rules} (hu : (P 0).count 0 = 2) (s : Bool) :
    (∃ l u, Split P s l u) ∨ (∃ z l m u v, Together P s z l m u v) := by
  have hs : (src P s).count 0 + (src P (!s)).count 0 = 2 :=
    (total _ (by decide) s).trans hu
  by_cases h : (src P s).count 0 = 1
  · obtain ⟨i,j,ha⟩ := once (clean s (P 0)) h
    obtain ⟨k,l,hb⟩ := once (clean (!s) (P 0)) (show (src P (!s)).count 0 = 1 by omega)
    refine .inl ⟨fun x => if x then k else i,fun x => if x then l else j,?_⟩
    rintro (_|_) <;> simp [src,ha,hb]
  · obtain ⟨z,hz,hz'⟩ : ∃ z, (src P (s ^^ z)).count 0 = 2 ∧
        (src P (s ^^ (!z))).count 0 = 0 := by
      by_cases he : (src P s).count 0 = 2
      · exact ⟨false,by simp [he],by simp;omega⟩
      · exact ⟨true,by simp;omega,by simp;omega⟩
    obtain ⟨l,m,u,e⟩ := twice (clean (s ^^ z) (P 0)) hz
    exact .inr ⟨z,l,m,u,_,e,pure (clean (s ^^ (!z)) (P 0)) hz'⟩

end ClockSpectra.Geometry
