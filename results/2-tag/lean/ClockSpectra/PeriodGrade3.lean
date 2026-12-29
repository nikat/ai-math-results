import ClockSpectra.PeriodThird

/-! Finite dyadic partitions with translations in thirds on each cone. -/
namespace ClockSpectra.PeriodTable
open Same

inductive ThirdGrade : Act → Prop where
  | unit (i : Int) : ThirdGrade (T3 i)
  | node {f a b : Act} {r : Bool} :
      Sections f r a b → ThirdGrade a → ThirdGrade b → ThirdGrade f

variable {f g : Act}

theorem ThirdGrade.integral {i : Int} (h : Grade f i) : ThirdGrade f := by
  induction h with
  | unit i => rw [←T3_three];exact .unit _
  | node s _ _ ha hb => exact .node s ha hb

theorem T3_sections (i : Int) : Sections (T3 i) (digit i)
    (T3 (carry3 i false)) (T3 (carry3 i true)) := by
  intro x p
  rw [T3_step]
  cases x <;> rfl

theorem ThirdGrade.right (hf : ThirdGrade f) (k : Int) : ThirdGrade (f ⋆ T3 k) := by
  induction hf generalizing k with
  | unit n => rw [T3_add]; exact .unit _
  | @node f a b r h _ _ iha ihb =>
    cases r <;> exact .node (h.join (T3_sections k)) (iha _) (ihb _)

theorem ThirdGrade.left (hg : ThirdGrade g) (k : Int) : ThirdGrade (T3 k ⋆ g) := by
  induction hg generalizing k with
  | unit n => rw [T3_add]; exact .unit _
  | @node g a b r h _ _ iha ihb =>
    have sec := (T3_sections k).join h
    cases hd : digit k <;> rw [hd] at sec
    · exact .node sec (iha _) (ihb _)
    · exact .node sec (ihb _) (iha _)

theorem ThirdGrade.comp (hf : ThirdGrade f) (hg : ThirdGrade g) : ThirdGrade (f ⋆ g) := by
  induction hf generalizing g with
  | unit n => exact hg.left n
  | @node f a b r h ha hb iha ihb =>
    cases hg with
    | unit n => exact (ThirdGrade.node h ha hb).right _
    | @node g c d s h' hc hd =>
      cases r
      · exact .node (h.join h') (iha hc) (ihb hd)
      · exact .node (h.join h') (iha hd) (ihb hc)
end ClockSpectra.PeriodTable
