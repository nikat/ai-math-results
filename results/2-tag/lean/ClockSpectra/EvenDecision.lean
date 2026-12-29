import ClockSpectra.EvenStates

/-! Deciding the even lower rule by tests on the first and last symbols
of the productive stripes. The tests also decide boundedness of the source
when its production is odd. -/
namespace ClockSpectra.EvenLower
open Geometry Terminal

def surrounded (w : Word) : Bool := w.head? == some 0 && w.getLast? == some 0

def classify (P : Rules) : Label :=
  let a := src P (phase P ^^ false)
  let b := src P (phase P ^^ true)
  if !parity (P 0) then .II
  else if a.count 0 = 1 then
    if b.head? = some 0 ∧ a.getLast? = some 0 then .IV else deleted P 0
  else if (a.isEmpty && surrounded b) || (b.isEmpty && surrounded a) then .III
  else deleted P 0

private theorem hd (i : Nat) (u : Word) : (ys i ++ 0::u).head? = some 0 ↔ i = 0 := by
  cases i <;> simp [ys,List.replicate_succ]

private theorem tl (i : Nat) (u : Word) : (u ++ 0::ys i).getLast? = some 0 ↔ i = 0 := by
  cases i with
  | zero => simp [ys]
  | succ i =>
    rw [List.getLast?_append,ys,List.replicate_succ,List.getLast?_cons_cons, ← List.replicate_succ,List.getLast?_replicate]
    simp

private theorem both (i m j : Nat) :
    surrounded (Geometry.double i m j) = true ↔ i = 0 ∧ j = 0 := by
  rw [surrounded,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,Geometry.double,hd]
  rw [show ys i ++ 0::(ys m ++ 0::ys j) = (ys i ++ 0::ys m) ++ 0::ys j by simp,tl]

private theorem single_count (i j) : (single i j).count 0 = 1 := by simp [single,ys,List.count_replicate]
private theorem pair_count (i m j) : (Geometry.double i m j).count 0 = 2 := by
  simp [Geometry.double,ys,List.count_replicate]
private theorem no_empty (i m j) : (Geometry.double i m j).isEmpty = false := by
  simp [Geometry.double]
private theorem only (i) : (ys i).count 0 = 0 := by simp [ys,List.count_replicate]

theorem settled (P : Rules) (he : P 2 = []) (hl : 0 ∉ P 1) (hb : (P 1).count 1 = 1)
    (hu : (P 0).count 0 = 2) (hy : parity (P 1) = false) :
    Profile.Settled P (classify P) 9 := by
  cases hp : parity (P 0) with
  | false =>
    simp only [classify,hp,Bool.not_false,ite_true]
    apply nullCase he
    rintro m ⟨w,hw⟩
    have hz (u : Word) : parity (u.flatMap P) = false := by
      induction u with
      | nil => rfl
      | cons i u ih =>
        rw [List.flatMap_cons,parity_append,ih,Bool.xor_false]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [hp,hy,he]
    exact (hw.2 []).symm.trans (hz w)
  | true =>
    have h : Setup P (phase P) := ⟨he,lower_form hl hb,hy,hp⟩
    rcases forms hu (phase P) with ⟨l,u,g⟩|⟨z,i,m,j,v,g⟩
    · simp only [classify,hp,Bool.not_true,Bool.false_eq_true,ite_false,g _,single_count,ite_true]
      simp only [single,hd,tl]
      split
      next hg => exact h.finish true (h.split_good g hg)
      next hg =>
        apply deleted_case he
        apply h.split_bad g
        omega
    · have test : classify P = if i = 0 ∧ j = 0 ∧ v = 0 then .III else deleted P 0 := by
        obtain ⟨ha,hb'⟩ := g
        simp only [classify,hp,Bool.not_true,Bool.false_eq_true,ite_false]
        cases z <;> simp only [Bool.not_false,Bool.not_true] at ha hb' <;> rw [ha,hb'] <;>
          simp [pair_count,no_empty,only,both,show (ys v).isEmpty = true ↔ v = 0 by simp [ys]] <;> grind
      rw [test]
      split
      next hg => exact h.finish false (h.together_good g (by omega))
      next hg => exact deleted_case he (h.together_bad g (by omega))

end ClockSpectra.EvenLower
