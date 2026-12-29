import HeapBounds.ReflectCombine
import HeapBounds.Accepted

/-!
# Descent of selected prices modulo a constant

A conditional child price records only charges incurred after selection.
A prepended visit includes its own charge. That discrepancy is independent
of the remaining word and drops out of a signed change.
-/
namespace HeapBounds.Truncation.Concrete
open Guard Guard.Law Guard.Letter Guard.Mark
open TermCheck.PrefixData.Reflect (tune Rule)
noncomputable section

def Apart (f g : Price) : Prop := ∃ c : ℝ, ∀ w, f w = g w + c

namespace Apart
variable {f g k l : Price} {m : ℕ}

theorem same (f : Price) : Apart f f := ⟨0,fun _ => (add_zero _).symm⟩

theorem trans (a : Apart f g) (b : Apart g k) : Apart f k := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,u⟩ := b
  exact ⟨s+r,fun w => by rw [h,u,add_assoc]⟩

theorem pre (h : Apart f g) (a : Letter) : Apart (fun w => f (a::w)) (fun w => g (a::w)) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun w => h (a::w)⟩

theorem price (hm : 1 < m) (t : Mark) (a : Apart f g) (b : Apart k l) :
    Apart (fun w => cost m w t f k) (fun w => cost m w t g l) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,u⟩ := b
  refine ⟨r+s,fun w => ?_⟩
  dsimp only
  rw [separate,separate,funext h,funext u,eval_add,eval_add,eval_const,eval_const,
    marginal_mass hm,marginal_mass hm]
  ring

theorem cancel (hm : 1 < m) (p : Phase) (d : Law Guard.Word)
    (a : Apart f g) (b : Apart k l) :
    priceChange m p d f k = priceChange m p d g l := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,u⟩ := b
  obtain ⟨h₁,h₂,e⟩ := marginal_prices hm p d
  rw [e,e,funext h,funext u,eval_add,eval_add,eval_const,eval_const,h₁,h₂]
  ring

theorem tweak (h : Apart f g) (r : Rule) (n : ℕ) : Apart (tune n r f) (tune n r g) := by
  obtain ⟨c,h⟩ := h
  cases r
  · refine ⟨c,fun w => ?_⟩
    simp only [tune,h]
    ring
  · refine ⟨c/2 + ((n:ℝ)*c-c)/(2*((n:ℝ)-1)),fun w => ?_⟩
    simp only [tune,h]
    ring
  · exact ⟨c,h⟩
end Apart

namespace Machine
variable {S : Type} {v c : ℕ} (M : Machine S v c)

def totalPrice (d : Dist S) : Price := fun w => d.eval (fun x => M.quote x w)
def following (d : Dist S) (a : Letter) := d.bind fun x => (M.run (letter a) x).out

theorem forget (d : Dist S) (a : Letter) :
    Apart (M.totalPrice (M.following d a)) (fun w => M.totalPrice d (a::w)) := by
  refine ⟨-d.eval (fun x => (M.run (letter a) x).fee),fun w => ?_⟩
  simp only [totalPrice,following,Machine.price,Step.price,Dist.bind,Dist.add]
  ring

theorem average (d e : Dist S) :
    M.totalPrice (Dist.mix Prob.half d e) = fun w => (M.totalPrice d w + M.totalPrice e w)/2 := by
  funext w
  simp only [totalPrice,Dist.mix,Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem paid_low (d : Dist S) {f : Price} (a : Apart (M.totalPrice d) f) (n : ℕ) :
    Apart (M.totalPrice (Dist.mix Prob.half (M.following d L) d)) (tune n .fair f) := by
  obtain ⟨c,h⟩ := (M.forget d L).trans (a.pre L)
  obtain ⟨r,u⟩ := a
  rw [M.average]
  exact ⟨(c+r)/2,fun w => by simp only [h,u,tune]; ring⟩
end Machine

namespace Machine
variable {S : Type} {v c : ℕ} (M : Machine S v c)

/-- The complementary part of the low call is exactly the high output
in the highest slot. Both sides are expectations of arbitrary functions. -/
def Highest (d : Dist S) (n : ℕ) (nonD : S → Bool) : Prop :=
  ∀ f : S → ℝ, (M.following d L).eval (fun x => if nonD x then 0 else f x) =
    (M.following d H).eval f / n

theorem selected_low {d : Dist S} {nonD : S → Bool} {n : ℕ}
    (hn : 1 < n) (h : M.Highest d n nonD) (f : S → ℝ) :
    ((M.following d L).given nonD).eval f =
      ((n:ℝ) * (M.following d L).eval f - (M.following d H).eval f) / ((n:ℝ)-1) := by
  have m : (1:ℝ) < n := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have r : 0 < (n:ℝ)-1 := by linarith
  have split (g : S → ℝ) : (M.following d L).portion nonD g =
      (M.following d L).eval g - (M.following d H).eval g / n := by
    rw [← h,← Dist.sub]
    apply congrArg (M.following d L).eval
    funext x
    cases hx : nonD x <;> simp [Dist.indicator,hx]
  have one := split (fun _ => 1)
  rw [Dist.portion_one,Dist.const,Dist.const] at one
  have p : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one pn).mpr m)
  have a := split f
  rw [Dist.portion_eq _ _ one p] at a
  apply mul_right_cancel₀ p.ne'
  rw [a]
  field_simp

theorem paid_part {d : Dist S} {nonD : S → Bool} {n : ℕ}
    (hn : 1 < n) (h : M.Highest d n nonD) {f : Price} (a : Apart (M.totalPrice d) f) :
    Apart (M.totalPrice (Dist.mix Prob.half ((M.following d L).given nonD) d))
      (tune n .vacant f) := by
  obtain ⟨r,h₁⟩ := (M.forget d L).trans (a.pre L)
  obtain ⟨s,h₂⟩ := (M.forget d H).trans (a.pre H)
  obtain ⟨t,h₃⟩ := a
  rw [M.average]
  refine ⟨t/2+((n:ℝ)*r-s)/(2*((n:ℝ)-1)),fun w => ?_⟩
  have he : M.totalPrice ((M.following d L).given nonD) w =
      ((n:ℝ)*M.totalPrice (M.following d L) w - M.totalPrice (M.following d H) w) /
        ((n:ℝ)-1) := M.selected_low hn h _
  simp only [he,h₁,h₂,h₃,tune]
  have m : 1 < (n:ℝ) := by exact_mod_cast hn
  have r₀ := sub_pos.mpr m
  field_simp
  ring
end Machine

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Apart.cancel
#print axioms HeapBounds.Truncation.Concrete.Machine.paid_part
