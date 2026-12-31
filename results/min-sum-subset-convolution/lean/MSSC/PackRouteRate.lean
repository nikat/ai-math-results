import MSSC.PackRouteGroup

/-! Uniform strict rank bound for grouped rectangular products. -/
namespace MSSC.Pack
variable {X Y Z A B C : Type} {S : X → Y → Z → Int} {T : A → B → C → Int}
  {r h c f k J n m : Nat}

theorem Integral.both (u : Integral S m) (v : Integral T n) :
    Integral (pair S T) (m*n) := by
  obtain ⟨I,l,a,b,d,g,e⟩ := u
  obtain ⟨K,p,x,y,z,w,t⟩ := v
  refine ⟨I × K,cross l p,fun i j => a i.1 j.1 * x i.2 j.2,
    fun i j => b i.1 j.1 * y i.2 j.2,fun i j => d i.1 j.1 * z i.2 j.2,
    by rw [cross_length]; exact Nat.mul_le_mul g w,?_⟩
  intro i j q
  rw [pair,← e,← t,← accum_pairs]
  apply accum_congr
  intro _ _
  dsimp only
  ac_rfl

theorem Integral.powers (u : Integral S m) (n : Nat) : Integral (power S n) (m^n) := by
  induction n with
  | zero =>
    exact ⟨Unit,[()],fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,Nat.le_refl _,fun _ _ _ => rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ]
    exact (ih.both u).select (Select.extend S n)

theorem Integral.toPlan (u : Integral (power S k) m) :
    ∃ p : List (Tensor.Term X Y Z k), Tensor.Represents S p ∧ p.length ≤ m := by
  obtain ⟨I,l,a,b,d,g,e⟩ := u
  refine ⟨l.map (fun i => ⟨a i,b i,d i⟩),?_,by simpa using g⟩
  intro x y z
  rw [List.map_map]
  exact e x y z

theorem Route.rate (R : Route S r h c f) {A B C P : Nat}
    (pa : 0 < A) (pb : 0 < B) (pc : 0 < C) (pk : 0 < k) (pf : 0 < f)
    (rate : (A*B+B*C+C*A)^2 < 4*A*B*C*P)
    (rows : r^k ≤ 2^A) (cols : c^k ≤ f^k*2^B) (inner : h^k ≤ 2^C)
    (small : f^k*2^P < J^k) :
    ∃ n, 0 < n ∧ Integral (power S n) (J^n) := by
  obtain ⟨m,pm,F⟩ := integral_rate A B C P pa pb pc rate
  let t := f^k*2^P
  have pt : 0 < t := Nat.mul_pos (Nat.pow_pos pf) (Nat.two_pow_pos _)
  let l := m*t
  have g := (F.powers t).select (rectangle_power _ _ _ t)
  have e : ∀ x, (2^(m*x))^t = ((2:Nat)^x)^l := by
    intro x; rw [← Nat.pow_mul,← Nat.pow_mul]; unfold l; congr 1; ac_rfl
  rw [e,e,e,e] at g
  have ps : c^(k*l) ≤ f^(k*l)*(2^B)^l := by
    rw [Nat.pow_mul,Nat.pow_mul f,← Nat.mul_pow]
    exact Nat.pow_le_pow_left cols _
  have rr : r^(k*l) ≤ (2^A)^l := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left rows _
  have ii : h^(k*l) ≤ (2^C)^l := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left inner _
  have v := (R.powers (k*l)).cost (g.select (rectangle_pad rr (Nat.le_refl _) ii))
    (Nat.pow_pos (Nat.two_pow_pos _)) ps
  refine ⟨k*l,Nat.mul_pos pk (Nat.mul_pos pm pt),v.mono ?_⟩
  rw [Nat.pow_mul f,Nat.pow_mul J,Nat.mul_assoc 2,← Nat.mul_pow]
  exact Rates.doubling pt small (Nat.le_mul_of_pos_left _ pm)

end MSSC.Pack
