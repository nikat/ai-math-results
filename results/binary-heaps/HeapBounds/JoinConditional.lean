import HeapBounds.JoinTags

/-!
# Prices of the matched side distributions

The empirical right mass splits into an ordinary case and two
surviving guards. We weight prices before conditioning, so that the
chosen and unchosen cases can be combined by conservation.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem right_shape (t : seven.Directed) (h : r15 t = true) :
    ∃ y z, t = .d (di d y) z := by
  rcases t with ⟨x,z⟩|⟨i,x,z⟩
  · rcases x with (⟨a,y⟩|⟨i,a,y⟩)|w
    · cases a with
      | inl a => exact ⟨y,z,rfl⟩
      | inr a => contradiction
    · contradiction
    · contradiction
  · contradiction

theorem tag_empty (x : thirtyOne.S) (h : right31 x = false) (b : Bool) :
    tagged b x = 0 := by
  rcases x with (⟨a,o⟩|⟨i,a,o⟩)|p
  · rfl
  · change r15 a = false at h
    change (if b = i then Dist.indicator r15 a else 0) = 0
    simp [Dist.indicator,h]
  · rfl

theorem high_edge (u : triple.S) : H true (di d u) = 3 := by
  have h : H true (di d u) = high 0 1 true := (Paid.visit7 true 0).1
  rw [h]
  norm_num [high]

theorem direct_right (y : triple.S) (z : seven.S) (o : fifteen.S) :
    let t := d31 (d15 (di d y) z) o
    hi t = 5 ∧ quote t = regular 0 1 := by
  dsimp only
  constructor
  · change H true (di d y)+(1:ℕ)+(1:ℕ) = 5
    rw [high_edge]
    norm_num
  · rw [quote_d,charge_d,child_d]

def flag (x : thirtyOne.S) := Dist.indicator right31 x

theorem right_point (x : thirtyOne.S) :
    flag x*hi x = 5*flag x+tagged true x ∧
    flag x*quote x =
      (flag x-tagged false x-tagged true x)*regular 0 1 +
      tagged false x*guardValue false 1 + tagged true x*guardValue true 1 := by
  cases hx : right31 x with
  | false =>
    have e : flag x = 0 := by simp [flag,Dist.indicator,hx]
    simp [e,tag_empty x hx]
  | true =>
    have e : flag x = 1 := by simp [flag,Dist.indicator,hx]
    rw [e]
    rcases x with (⟨a,o⟩|⟨i,a,o⟩)|p
    · cases a with
      | inl t =>
        obtain ⟨y,z,rfl⟩ := right_shape t hx
        let w := d31 (d15 (di d y) z) o
        change 1*hi w = 5*1+0 ∧ 1*quote w =
          (1-0-0)*regular 0 1+0*guardValue false 1+0*guardValue true 1
        have h := direct_right y z o
        simp only [w,h.1,h.2,one_mul,mul_one,zero_mul,sub_zero,add_zero,and_self]
      | inr t => contradiction
    · obtain ⟨y,z,rfl⟩ := right_shape a hx
      rw [hi_e,high_edge,quote_e,guard_d]
      cases i <;> norm_num [tagged,Dist.indicator,r15,r7,di,d,Level.dir]
    · contradiction

theorem right_cost (f : thirtyOne.S → ℝ) :
    rightMass * rightSide.eval (fun x => f (.inl x)) =
      law31.eval (fun x => flag x*f x) := by
  have hr : 0 < law31.probability right31 := by rw [right_probability]; norm_num
  have e := Dist.restore law31 right31 hr (asKnown thirtyOne default31)
    Sum.inl known_right f
  unfold rightSide
  rw [e,mul_comm,right_exact,← right_probability,Dist.given_eval _ _ hr]
  rfl

theorem flag_eval : law31.eval flag = rightMass := by
  rw [right_exact]
  exact right_probability

theorem right_high :
    rightMass*rightSide.eval (fun t => hi (.inl t)) = rightHigh rightMass bMass := by
  rw [right_cost]
  have e (x : thirtyOne.S) := (right_point x).1
  simp only [e,Dist.add,Dist.mul,flag_eval,tagB,rightHigh]

theorem right_ordinary :
    rightMass*rightSide.eval (fun t => quote (.inl t)) =
    rightOrd rightMass aMass bMass := by
  rw [right_cost]
  have e (x : thirtyOne.S) := (right_point x).2
  simp only [e,Dist.add,Dist.sub,Dist.scale_right,flag_eval,tagA,tagB,rightOrd]

theorem right_low :
    rightMass*rightSide.eval (fun t => lo (.inl t)) =
    rightLow rightMass aMass bMass := by
  have m := right_ordinary
  simp only [quote,price,div_eq_inv_mul,Dist.mul,Dist.add] at m
  rw [rightLow,← right_high]
  rw [← m]
  ring

theorem left_ordinary : leftSide.eval (fun t => quote (.inl t)) = leftOrd := by
  apply Marginal.left_const
  intro t h
  obtain ⟨y,rfl⟩ := Marginal.left_shape t h
  change quote (d31 (node 2 2 true) y) = _
  rw [quote_d,charge15]
  rfl

end
end HeapBounds.Truncation.Concrete.Boundary.Join

