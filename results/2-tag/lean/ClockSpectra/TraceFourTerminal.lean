import ClockSpectra.TraceFourUniform
import ClockSpectra.PeriodGrade3

/-!
# Terminal translations and physical bounds

A balanced product at a uniform stage translates by a third of an
integer. Its first sections conserve the quantity 2k+l, giving an
independent bound on all physical word lengths.
-/
namespace ClockSpectra.Trace.Four.Stage
open Same PeriodTable
variable {P : Rules} {s : Stage P} {w : Word}

def Ready (P : Rules) (w : Word) := Bounded P w ∧ ThirdGrade (op P true w)

theorem ready_sections (h : ∀ x, Ready P (sweep P x w)) : Ready P w := by
  obtain ⟨⟨N,hN⟩,a⟩ := h true
  obtain ⟨⟨M,hM⟩,b⟩ := h false
  constructor
  · refine ⟨max w.length (max N M),?_⟩
    intro xs
    cases xs with
    | nil => exact Nat.le_max_left ..
    | cons x xs =>
      rw [run]
      cases x <;> have := hN xs <;> have := hM xs <;> omega
  · exact ThirdGrade.node (r := ClockSpectra.parity w)
      (fun x p => by rw [op_step]; cases x <;> rfl) a b

theorem ready_product (h : ∀ i, Ready P (s.u i)) (w : Word) :
    Ready P (w.flatMap s.u) := by
  induction w with
  | nil =>
    refine ⟨(realizes_nil P).1,?_⟩
    rw [List.flatMap_nil,op_nil,←T3_zero]
    exact .unit _
  | cons i w ih =>
    rw [List.flatMap_cons,Ready,op_append]
    exact ⟨bounded_append.mpr ⟨(h i).1,ih.1⟩,(h i).2.comp ih.2⟩

theorem ready_up {z : Bool} (hs : s.q z = 4) (h : ∀ i, Ready P ((descend hs).u i)) :
    ∀ i, Ready P (s.u i) := by
  intro i
  apply ready_sections
  intro x
  rw [s.section_eq,←rewrite_flat hs]
  exact ready_product (s := descend hs) h _

theorem Uniform.split (hu : s.Uniform) : s.EvenSplit := by
  intro x
  rw [←s.visit_sum,hu x false,hu x true]

def Balanced (s : Stage P) (w : Word) := ∀ x, 2*(s.sub x w).count 1 = w.count 0

theorem Uniform.bal (hu : s.Uniform) (w : Word) (x : Bool) : s.Balanced (s.sub x w) := by
  have exact' (y : Bool) : (s.sub y (s.sub x w)).count 1 = w.count 1 := by
    induction w generalizing x y with
    | nil => rfl
    | cons i w ih =>
      rw [sub,sub_append,List.count_append,ih,List.count_cons]
      by_cases hi : i = 1
      · subst i
        rw [show (s.sub y (s.r 1 x)).count 1 = 1 from hu x y]
        simp [Nat.add_comm]
      · simp [s.zeroX (s.noY hi x),hi]
  intro y
  have he := two_rows hu.split w x
  unfold k l at he
  rw [exact']
  omega

def mass (w : Word) := 2*w.count 1 + w.count 0

theorem conserved (hu : s.Uniform) (hw : s.Balanced w) (x : Bool) :
    mass (s.sub x w) = mass w := by
  have he := two_rows hu.split w x
  unfold k l at he
  have := hw x
  unfold mass
  omega

theorem terminal_bound (hu : s.Uniform) (hw : s.Balanced w) : Bounded P (w.flatMap s.u) := by
  let N := weight s.u w + (2*s.a+2*s.b)*mass w + 1
  have aux (xs : List Bool) (v : Word) (hv : s.Balanced v) (hs : mass v = mass w)
      (hn : weight s.u v ≤ N) : (run P (v.flatMap s.u) xs).length ≤ N := by
    induction xs generalizing v with
    | nil => exact hn
    | cons x xs ih =>
      rw [run,s.sub_flat]
      have hz := (conserved hu hv x).trans hs
      apply ih _ (hu.bal v x) hz
      have e := s.sizes v x
      have h1 := Nat.mul_le_mul_left (2*s.a) (show (s.sub x v).count 1 ≤ mass w by
        rw [←hz]; unfold mass; omega)
      have h2 := Nat.mul_le_mul_left (2*s.b) (show (s.sub x v).count 0 ≤ mass w by
        rw [←hz]; unfold mass; omega)
      have h3 : (x ^^ ClockSpectra.parity (v.flatMap s.u)).toNat ≤ 1 := by
        cases (x ^^ ClockSpectra.parity (v.flatMap s.u)) <;> decide
      unfold N at *
      rw [Nat.add_mul] at hn ⊢
      omega
  exact ⟨N,fun xs => aux xs w hw rfl (by unfold N; omega)⟩

def amount (s : Stage P) (w : Word) : Int :=
  3*(weight s.u w : Int) - (s.a + 4*(s.b : Int))*l w - (4*(s.a : Int) + 4*(s.b : Int))*k w

theorem amount_step (hu : s.Uniform) (hw : s.Balanced w) (x : Bool) :
    2*s.amount (s.sub (true ^^ x) w) =
      s.amount w + 3*(x.toNat : Int) - 3*((x ^^ ClockSpectra.parity (w.flatMap s.u)).toNat : Int) := by
  have he := congrArg Int.ofNat (s.sizes w (true ^^ x))
  rw [Bool.xor_assoc] at he
  have flip (z : Bool) : ((true ^^ z).toNat : Int) = 1-(z.toNat : Int) := by
    cases z <;> rfl
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,
    show ((2:Nat):Int)=2 by rfl,flip] at he
  have hx := two_rows hu.split w (true ^^ x)
  have hy := congrArg Int.ofNat (hw (true ^^ x))
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at hy
  unfold amount
  unfold k l at *
  grind only

theorem terminal_shift (hu : s.Uniform) (hw : s.Balanced w) :
    op P true (w.flatMap s.u) = T3 (s.amount w) := by
  funext p n
  induction n generalizing p w with
  | zero =>
    have he := amount_step hu hw false
    have hf : digit (s.amount w) = ClockSpectra.parity (w.flatMap s.u) := by
      cases hp : ClockSpectra.parity (w.flatMap s.u) <;>
        simp [hp] at he <;> simp [digit] <;> omega
    rw [show p = prepend (p 0) (shift p) by funext j; cases j <;> rfl,
      op_step,T3_step,hf]
    rfl
  | succ n ih =>
    obtain ⟨x,p,rfl⟩ : ∃ x q, p = prepend x q :=
      ⟨p 0,shift p,by funext j; cases j <;> rfl⟩
    have he := amount_step hu hw false
    have hf : digit (s.amount w) = ClockSpectra.parity (w.flatMap s.u) := by
      cases hp : ClockSpectra.parity (w.flatMap s.u) <;>
        simp [hp] at he <;> simp [digit] <;> omega
    rw [op_step,T3_step,hf,s.sub_flat,←amount_step hu hw x,Int.mul_ediv_cancel_left _ (by decide)]
    exact ih (hu.bal _ _) p

theorem ready_terminal (hu : s.Uniform) : ∀ i, Ready P (s.u i) := by
  intro i
  apply ready_sections
  intro x
  have hb : s.Balanced (s.r i x) := by simpa [sub] using hu.bal [i] x
  rw [s.section_eq]
  exact ⟨terminal_bound hu hb,by rw [terminal_shift hu hb]; exact .unit _⟩

end ClockSpectra.Trace.Four.Stage

