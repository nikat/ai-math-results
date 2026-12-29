import HeapBounds.Descent
import HeapBounds.Pools63

/-!
# Identifying the surviving conditional law

At an unordered node only the highest slot returns a D mark.
All remaining outputs, including deferred ones, pass the non-D test.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Machine
variable {S : Type} {v c : ℕ} (M : Machine S v c)

theorem under_filter (d : Dist S) (p : S → Bool) (hp : 0 < d.probability p) (n : ℕ)
    (nonD : S → Bool)
    (h : ∀ x, p x = true → ∀ f : S → ℝ,
      (M.run false x).out.eval (fun z => if nonD z then 0 else f z) =
        (M.run true x).out.eval f / n) : M.Highest (d.given p) n nonD := by
  intro f
  let g := fun z => if nonD z then 0 else f z
  let e := fun x => (M.run false x).out.eval g
  let u := fun x => (M.run true x).out.eval f
  have eq : (d.given p).eval (fun x => e x - (1/n)*u x) = 0 := by
    apply Dist.constant_given _ _ hp
    intro x hx
    change (M.run false x).out.eval (fun z => if nonD z then 0 else f z) - _ = _
    rw [h x hx]
    unfold u
    ring
  rw [Dist.sub,Dist.mul,sub_eq_zero] at eq
  change (d.given p).eval e = (d.given p).eval u / n
  rw [eq]
  ring

theorem under_map {T : Type} (d : Dist T) (g : T → S) (n : ℕ) (nonD : S → Bool)
    (h : ∀ t, ∀ f : S → ℝ,
      (M.run false (g t)).out.eval (fun z => if nonD z then 0 else f z) =
        (M.run true (g t)).out.eval f / n) : M.Highest (d.map g) n nonD := by
  intro f
  let e := fun t => (M.run true (g t)).out.eval f
  change d.eval (fun t => (M.run false (g t)).out.eval (fun z => if nonD z then 0 else f z)) =
    d.eval e / n
  have eq : (fun t => (M.run false (g t)).out.eval (fun z => if nonD z then 0 else f z)) =
      (fun t => (1/n)*e t) := funext fun t => by rw [h]; unfold e; ring
  rw [eq,Dist.mul]
  ring
end Machine

namespace Boundary

def take5 (z : layer5.S) := !thirtyOne.isD z
def take6 (z : layer6.S) := !layer5.isD z

theorem unordered5 (x y : thirtyOne.S) (f : layer5.S → ℝ) :
    (run5.run false (thirtyOne.unknown x y)).out.eval (fun z => if take5 z then 0 else f z) =
      (run5.run true (thirtyOne.unknown x y)).out.eval f / 63 := by
  let top := fun x y => (thirtyOne.high true x).out.eval fun z => f (thirtyOne.dir z y)
  let other := fun x y => (thirtyOne.low true x).out.eval fun z =>
    if take5 (thirtyOne.returned y z) then 0 else f (thirtyOne.returned y z)
  have zero (r s : thirtyOne.S) : other r s = 0 := by
    have eq : (fun z => if take5 (thirtyOne.returned s z) then 0 else f (thirtyOne.returned s z)) =
        fun _ => (0:ℝ) := by funext z; cases z <;> rfl
    unfold other
    rw [eq,Dist.const]
  change Prob.half.combine ((Prob.reciprocal 63).combine (top x y) (other x y))
    ((Prob.reciprocal 63).combine (top y x) (other y x)) =
    Prob.half.combine (top x y) (top y x)/63
  rw [zero,zero]
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring
theorem unordered6 (x y : layer5.S) (f : layer6.S → ℝ) :
    (run6.run false (layer5.unknown x y)).out.eval (fun z => if take6 z then 0 else f z) =
      (run6.run true (layer5.unknown x y)).out.eval f / 127 := by
  let top := fun x y => (layer5.high true x).out.eval fun z => f (layer5.dir z y)
  let other := fun x y => (layer5.low true x).out.eval fun z =>
    if take6 (layer5.returned y z) then 0 else f (layer5.returned y z)
  have zero (r s : layer5.S) : other r s = 0 := by
    have eq : (fun z => if take6 (layer5.returned s z) then 0 else f (layer5.returned s z)) =
        fun _ => (0:ℝ) := by funext z; cases z <;> rfl
    unfold other
    rw [eq,Dist.const]
  change Prob.half.combine ((Prob.reciprocal 127).combine (top x y) (other x y))
    ((Prob.reciprocal 127).combine (top y x) (other y x)) =
    Prob.half.combine (top x y) (top y x)/127
  rw [zero,zero]
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem pool5_high (hv : 0 < law63.probability scoreV) :
    run5.Highest pool5 63 take5 := by
  apply run5.under_filter law63 scoreV hv
  intro t ht
  change unreserved t && decide (9 < score63 t) = true at ht
  have hu := (Bool.and_eq_true _ _).mp ht |>.1
  change thirtyOne.Next at t
  rcases t with z| (⟨x,y⟩|⟨x,y⟩)
  · contradiction
  · exact unordered5 x y
  · contradiction

theorem pool6_high : run6.Highest pool6 127 take6 := by
  unfold pool6 Level.continuing
  dsimp only
  apply run6.under_map
  intro z
  exact unordered6 z.1 z.2

end Boundary
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Boundary.pool5_high
#print axioms HeapBounds.Truncation.Concrete.Boundary.pool6_high
