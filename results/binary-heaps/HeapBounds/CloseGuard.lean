import HeapBounds.CloseSide
import HeapBounds.JoinConditional

/-! The marginal price change produced by selecting the two children
before the first ordinary formation. Only the newly incurred debt is
needed, since all debt carried into the operation cancels. -/
namespace HeapBounds.Truncation.Concrete.Count.Closing
open Boundary
open Boundary.Marginal (di)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def J (x : thirtyOne.Known) := (thirtyOne.J true x).out.eval knownF
def K (x : thirtyOne.Known) := (thirtyOne.K true x).out.eval F

theorem known_D (x : thirtyOne.Known) :
    D (.inl x) fixed = J x / 21 + 20/21*K x := by
  rw [vacant_mean,no_debt,add_zero]
  change (Prob.reciprocal 63).combine (J x)
    ((Prob.reciprocal 31).combine (J x) (K x)) = _
  norm_num [Prob.combine,Prob.reciprocal]
  ring

theorem known_E (x : thirtyOne.Known) :
    E false x fixed = 2/63*J x + 61/63*K x := by
  rw [guard_mean,no_debt,add_zero]
  change (Prob.reciprocal 63).combine (J x)
    ((Prob.reciprocal 62).combine (J x) (K x)) = _
  norm_num [Prob.combine,Prob.reciprocal]
  ring

theorem known_B (x : thirtyOne.Known) (h : J x = knownF x) (l : K x = knownF x) :
    E true x fixed = knownF x := by
  rw [guard_mean,no_debt,add_zero]
  change (Prob.reciprocal 63).combine (J x)
    ((Prob.reciprocal 62).combine (J x)
      ((Prob.reciprocal 31).combine (J x) (K x))) = _
  rw [h,l]
  unfold Prob.combine
  ring

theorem left_debt (y : fifteen.S) :
    J (.d (code 12) y) = knownF (.d (code 12) y) ∧
    K (.d (code 12) y) = knownF (.d (code 12) y) + 4/5 := by
  let a := ((0:ℝ)+0)+((0:ℝ)+0) + fifteen.finish y
  let b := Prob.half.combine a a
  let t := (Prob.reciprocal 3).combine ((0:ℝ)+(1:ℕ)) (0+(1:ℕ)) +
    (Prob.reciprocal 3).combine 0 0
  let q := t+0+(0+0)+fifteen.finish y
  let u := (Prob.reciprocal 7).combine a q
  let v := (Prob.reciprocal 15).combine b (Prob.half.combine u u)
  constructor
  · change Prob.half.combine b b = a
    unfold b Prob.combine
    ring
  · change Prob.half.combine v v = a + 4/5
    norm_num [a,b,v,u,q,t,Prob.combine,Prob.half,Prob.reciprocal]
    ring

theorem right_plain (y : triple.S) (z : seven.S) (o : fifteen.S) :
    let x : thirtyOne.Known := .d (.inl (.d (di d y) z)) o
    J x = knownF x ∧ K x = knownF x := by
  let a := ((0:ℝ)+0) + seven.finish z + fifteen.finish o
  let b := (Prob.reciprocal 7).combine a ((Prob.reciprocal 3).combine a a)
  change a = a ∧ (Prob.reciprocal 15).combine a b = a
  refine ⟨rfl, ?_⟩
  unfold b Prob.combine
  ring

theorem right_guard (i : Bool) (y : triple.S) (z : seven.S) (o : fifteen.S) :
    let x : thirtyOne.Known := .e i (.d (di d y) z) o
    J x = knownF x ∧ K x = knownF x := by
  let a := ((0:ℝ)+0) + seven.finish z + fifteen.finish o
  let b := fifteen.finish o + (((0:ℝ)+0) + seven.finish z)
  let c (v : ℝ) := (Prob.reciprocal 7).combine v ((Prob.reciprocal 3).combine v v)
  have h : b = a := add_comm _ _
  cases i
  · change a = a ∧ (Prob.reciprocal 30).combine a (c a) = a
    refine ⟨rfl, ?_⟩
    unfold c Prob.combine
    ring
  · change a = a ∧ (Prob.reciprocal 30).combine a
      ((Prob.reciprocal 15).combine b (c b)) = a
    rw [h]
    refine ⟨rfl, ?_⟩
    unfold c Prob.combine
    ring

theorem right_debt (x : fifteen.Directed) (h : right31 (.inl x) = true) :
    E true x fixed = knownF x := by
  apply known_B <;> rcases x with ⟨a,o⟩|⟨i,t,o⟩
  · cases a with
    | inl t =>
      obtain ⟨y,z,rfl⟩ := Join.right_shape t h
      exact (right_plain y z o).1
    | inr t => contradiction
  · obtain ⟨y,z,rfl⟩ := Join.right_shape t h
    exact (right_guard i y z o).1
  · cases a with
    | inl t =>
      obtain ⟨y,z,rfl⟩ := Join.right_shape t h
      exact (right_plain y z o).2
    | inr t => contradiction
  · obtain ⟨y,z,rfl⟩ := Join.right_shape t h
    exact (right_guard i y z o).2

theorem right_neutral :
    rightSide.eval (fun x => E true x fixed) = rightSide.eval knownF := by
  rw [← sub_eq_zero, ← Dist.sub]
  have p : 0 < law31.probability right31 := by rw [right_probability]; norm_num
  apply Dist.constant_given law31 right31 p
    (fun x => E true (asKnown thirtyOne default31 x) fixed -
      knownF (asKnown thirtyOne default31 x)) 0
  intro x hx
  exact sub_eq_zero.mpr (right_debt _ (by erw [known_right x hx]; exact hx))

theorem left_increment :
    leftSide.eval (fun x => E false x fixed) = leftSide.eval knownF + 244/315 ∧
    leftSide.eval (fun x => D (.inl x) fixed) = leftSide.eval knownF + 16/21 := by
  constructor <;> rw [add_comm,← sub_eq_iff_eq_add,← Dist.sub] <;>
    apply Marginal.left_const <;> intro x h <;>
    obtain ⟨y,rfl⟩ := Marginal.left_shape x h
  · erw [known_E,(left_debt y).1,(left_debt y).2]
    ring
  · erw [known_D,(left_debt y).1,(left_debt y).2]
    ring

end
end HeapBounds.Truncation.Concrete.Count.Closing
