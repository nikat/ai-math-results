import ClockSpectra.PeriodTableSearch

/-!
# Refining a graded action to a finite depth

On sufficiently deep cylinders every tail action is a shift by a third
with numerator between minus three and three. At a branching node take the larger of the two
depths. For a translation use the contraction of the carry.
-/
namespace ClockSpectra.PeriodTable
open Profile Same

def FlatAt (f : Act) (xs : List Bool) : Prop :=
  ∃ (ys : List Bool) (i : Int), ys.length = xs.length ∧ i.natAbs ≤ 3 ∧
    ∀ p, f (putList xs p) = putList ys (T3 i p)

theorem flat_shift (xs : List Bool) (i : Int) (hi : i.natAbs ≤ xs.length + 3) :
    FlatAt (T3 i) xs := by
  induction xs generalizing i with
  | nil => exact ⟨[],i,rfl,hi,fun _ => rfl⟩
  | cons x xs ih =>
    have h : (carry3 i x).natAbs ≤ xs.length + 3 := by
      rw [List.length_cons] at hi
      cases x <;> by_cases e : i%2=1 <;> simp [carry3,digit,e] <;> omega
    obtain ⟨ys,k,hl,hk,he⟩ := ih _ h
    refine ⟨(x ^^ digit i)::ys,k,by simp [hl],hk,fun p => ?_⟩
    unfold carry3 at he
    rw [putList,T3_step,he,putList]

theorem grade_flat {f : Act} (h : ThirdGrade f) :
    ∃ d, ∀ xs : List Bool, d ≤ xs.length → FlatAt f xs := by
  induction h with
  | unit i => exact ⟨i.natAbs,fun xs hx => flat_shift xs i (by omega)⟩
  | @node f a b r sec _ _ ha hb =>
    obtain ⟨d,hd⟩ := ha
    obtain ⟨e,he⟩ := hb
    refine ⟨max d e + 1,?_⟩
    intro xs hx
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      rw [List.length_cons] at hx
      have hc : FlatAt (pick a b x) xs := by
        cases x
        · exact hd xs (by omega)
        · exact he xs (by omega)
      obtain ⟨ys,k,hl,hk,eq⟩ := hc
      refine ⟨(x ^^ r)::ys,k,by simp [hl],hk,fun p => ?_⟩
      rw [putList,sec,eq,putList]

def residual (P : Rules) (w : List (Fin 3)) : List Bool → List (Fin 3)
  | [] => w
  | x::xs => residual P (sweep P (true ^^ x) w) xs

def output (P : Rules) (w : List (Fin 3)) : List Bool → List Bool
  | [] => []
  | x::xs => (x ^^ parity w) :: output P (sweep P (true ^^ x) w) xs

theorem output_length (P : Rules) (w : List (Fin 3)) (xs : List Bool) :
    (output P w xs).length = xs.length := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp [output,ih]

theorem residual_bounded {P : Rules} {w : List (Fin 3)} (hb : Bounded P w) (xs : List Bool) :
    Bounded P (residual P w xs) := by
  induction xs generalizing w with
  | nil => exact hb
  | cons x xs ih =>
    obtain ⟨B,h⟩ := hb
    exact ih ⟨B,fun ys => h ((true ^^ x)::ys)⟩

theorem op_put (P : Rules) (w : List (Fin 3)) (xs : List Bool) (p : Mask) :
    op P true w (putList xs p) =
      putList (output P w xs) (op P true (residual P w xs) p) := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => rw [putList,op_step,ih,output,putList,residual]

def row (P : Rules) (w : List (Fin 3)) (hb : Bounded P w) (xs : List Bool) : Option Int :=
  offset? P (residual P w xs) (residual_bounded hb xs)

theorem row_exists {P : Rules} {w : List (Fin 3)} (hb : Bounded P w)
    (hg : ThirdGrade (op P true w)) :
    ∃ d, ∀ xs : List Bool, d ≤ xs.length → (row P w hb xs).isSome = true := by
  obtain ⟨d,hd⟩ := grade_flat hg
  refine ⟨d,fun xs hx => ?_⟩
  obtain ⟨ys,i,hl,hi,he⟩ := hd xs hx
  apply offset_complete _ hi
  funext p
  have eq := he p
  rw [op_put] at eq
  exact (putList_eq ((output_length P w xs).trans hl.symm) eq).2

theorem row_spec (P : Rules) (w : List (Fin 3)) (hb : Bounded P w) (xs : List Bool)
    (h : (row P w hb xs).isSome = true) (p : Mask) :
    op P true w (putList xs p) = putList (output P w xs) (T3 ((row P w hb xs).getD 0) p) := by
  rw [op_put,offset_sound h]
  rfl

end ClockSpectra.PeriodTable


