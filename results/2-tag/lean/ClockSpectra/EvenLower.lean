import ClockSpectra.Geometry

/-!
# One even lower rule with one self-copy
The input to the two bottom copies of the same state need not agree.
We count the lower tokens before and after the surviving upper block.
-/
namespace ClockSpectra.EvenLower
open Geometry Terminal

structure Setup (P : Rules) (s : Bool) : Prop where
  erase : P 2 = []
  base : Lower P s
  even : parity (P 1) = false
  active : parity (P 0) = true

variable {P : Rules} {s : Bool} {l u : Bool → Nat}
def T (P : Rules) (a : Nat) := pow (P 1) a
def singleBlock (P : Rules) (a b : Nat) := T P a ++ (P 0 ++ T P b)
def twoBlock (P : Rules) (a m b : Nat) := T P a ++ (P 0 ++ (T P m ++ (P 0 ++ T P b)))

theorem tadd (P : Rules) (a b : Nat) : T P (a+b) = T P a ++ T P b := pow_add ..
@[simp] theorem tz (P : Rules) : T P 0 = [] := rfl
theorem ty (P : Rules) (n : Nat) : (ys n).flatMap P = T P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((1 : Fin 3) :: ys n).flatMap P = _
    rw [List.flatMap_cons,ih]
    exact (pow_succ _ n).symm

theorem Setup.lower_step (h : Setup P s) (x : Bool) :
    sweep P (s ^^ x) (P 1) = if x then P 1 else [] := by
  rw [reduced_sweep h.erase]
  change (sink P (s ^^ x)).flatMap P = _
  rw [h.base]
  cases x <;> simp

theorem Setup.ne (h : Setup P s) : 1 ≤ (P 1).length := by
  have ht := h.base true
  by_cases he : P 1 = []
  · simp [sink,he,Opposite.reduced,stripe] at ht
  · have := mt List.length_eq_zero_iff.mp he; omega

theorem Setup.tpar (h : Setup P s) (a) : parity (T P a) = false := by
  unfold T
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ,parity_append,h.even,ih];rfl

theorem Setup.tlen (_h : Setup P s) (a) : (T P a).length = a * (P 1).length := by
  unfold T
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem Setup.tsweep (h : Setup P s) (a) (x : Bool) :
    sweep P (s ^^ x) (T P a) = T P (if x then a else 0) := by
  unfold T
  induction a with
  | zero => cases x <;> rfl
  | succ a ih =>
    rw [pow_succ,sweep_append,h.lower_step,h.even,Bool.xor_false,ih]
    cases x <;> simp

theorem Setup.lower_zero (h : Setup P s) : Realizes P (P 1) zero := by
  have aux (xs) : run P (P 1) xs = P 1 ∨ run P (P 1) xs = [] := by
    induction xs with
    | nil => exact .inl rfl
    | cons y xs ih =>
      obtain ⟨x,rfl⟩ : ∃ x, y = (s ^^ x) := ⟨s ^^ y,by simp⟩
      rw [run,h.lower_step]
      cases x
      · exact .inr (run_nil_word P xs)
      · exact ih
  exact ⟨⟨(P 1).length,fun xs => by rcases aux xs with e|e <;> simp [e]⟩,
    fun xs => by rcases aux xs with e|e <;> simp [e,zero,h.even]⟩

theorem Setup.finish (h : Setup P s) (ν : Bool) (hh : Realizes P (P 0) (atom ν true)) :
    Profile.Settled P (line ν) 9 := by
  refine uniform_line h.erase (Short.ofGen hh) ?_
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact atomic_of hh
  · unfold Atomic
    rw [h.even,atom_false]
    exact h.lower_zero
  · rw [h.erase]; exact atomic_nil P ν


theorem grow (f : Nat → Nat → Word) (p : Bool)
    (len : ∀ a b, a+b ≤ (f a b).length)
    (next : ∀ a b, ∃ u v, a+b < u+v ∧ sweep P p (f a b) = f u v)
    (a b : Nat) : ¬Bounded P (f a b) := by
  rintro ⟨B,h⟩
  suffices ∀ t i j, B < i+j+t → (∀ xs, (run P (f i j) xs).length ≤ B) → False
    from this (B+1) a b (by omega) h
  intro t
  induction t with
  | zero =>
    intro i j h₁ h₂
    have he : (f i j).length ≤ B := h₂ []
    have := len i j
    omega
  | succ t ih =>
    intro i j h₁ h₂
    obtain ⟨u,v,hu,hv⟩ := next i j
    exact ih u v (by omega) (fun xs => by rw [← hv]; exact h₂ (p::xs))

theorem Setup.tge (h : Setup P s) (a : Nat) : a ≤ (T P a).length := by
  rw [h.tlen]; exact Nat.le_mul_of_pos_right _ h.ne

theorem Setup.split_step (h : Setup P s) (g : Split P s l u) (x : Bool) :
    sweep P (s ^^ x) (P 0) = singleBlock P (l x) (u x) := by
  rw [reduced_sweep h.erase]
  change (src P (s ^^ x)).flatMap P = _
  rw [g,single,List.flatMap_append,ty,List.flatMap_cons,ty]
  rfl

theorem Setup.split_next (h : Setup P s) (g : Split P s l u) (x : Bool) (a b : Nat) :
    sweep P (s ^^ x) (singleBlock P a b) =
      singleBlock P ((if x then a else 0) + l x) (u x + if x then 0 else b) := by
  unfold singleBlock
  rw [sweep_append,h.tpar,Bool.xor_false,sweep_append,h.active,
      h.tsweep,h.split_step g,show (s ^^ x ^^ true) = (s ^^ (!x)) by cases x <;> simp,
      h.tsweep,singleBlock,tadd,tadd]
  cases x <;> simp [List.append_assoc]

theorem Setup.split_bad (h : Setup P s) (g : Split P s l u)
    (bad : l true ≠ 0 ∨ u false ≠ 0) : ¬Bounded P [0] := by
  intro hw
  have hb : Bounded P (singleBlock P 0 0) := by
    obtain ⟨M,hM⟩ := hw
    exact ⟨M,fun xs => by simpa [run,sweep,singleBlock] using hM (false::xs)⟩
  have len (a b : Nat) : a+b ≤ (singleBlock P a b).length := by
    simp only [singleBlock,List.length_append]
    have := h.tge a; have := h.tge b; omega
  rcases bad with h₁|h₂
  · have auxRun :
        ∀ k, ∃ u' v', k ≤ u' ∧ ∀ M, (∀ xs, (run P (singleBlock P 0 0) xs).length ≤ M) →
          (singleBlock P u' v').length ≤ M := by
      intro k
      refine ⟨k*l true,if k = 0 then 0 else u true, Nat.le_mul_of_pos_right _ (by omega),?_⟩
      intro M hM
      have aux (j : Nat) : ∀ xs, (run P
          (singleBlock P (j*l true) (if j=0 then 0 else u true)) xs).length ≤ M := by
        induction j with
        | zero => simpa using hM
        | succ j ih =>
          intro xs
          have ht := ih ((s ^^ true)::xs)
          rw [run,h.split_next g] at ht
          simpa [Nat.succ_mul] using ht
      exact aux k []
    obtain ⟨B,hB⟩ := hb
    obtain ⟨i,j,hk,hh⟩ := auxRun (B+1)
    have := hh _ hB; have := len i j; omega
  · obtain ⟨B,hB⟩ := hb
    have aux (j : Nat) : ∀ xs, (run P
        (singleBlock P (if j=0 then 0 else l false) (j*u false)) xs).length ≤ B := by
      induction j with
      | zero => simpa using hB
      | succ j ih =>
        intro xs
        have ht := ih ((s ^^ false)::xs)
        rw [run,h.split_next g] at ht
        simpa [Nat.succ_mul,Nat.add_comm] using ht
    have hb' := aux (B+1) []
    simp only [run] at hb'
    have hk := len (if B+1=0 then 0 else l false) ((B+1)*u false)
    have := Nat.le_mul_of_pos_right (B+1) (show 0 < u false by omega)
    omega

end ClockSpectra.EvenLower
