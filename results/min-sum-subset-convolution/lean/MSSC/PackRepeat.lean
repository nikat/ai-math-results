import MSSC.PackRound

/-! Buy a fixed number of copies once, avoiding any cancellation
law for the asymptotic rank of a direct sum. -/
namespace MSSC.Pack
variable {X Y Z A B C : Type} {S : X → Y → Z → Int} {T : A → B → C → Int}

def Single (S : X → Y → Z → Int) := ∃ x y z, S x y z = 1

theorem Single.mul (u : Single S) (v : Single T) : Single (pair S T) := by
  obtain ⟨x,y,z,a⟩ := u
  obtain ⟨i,j,k,b⟩ := v
  exact ⟨(x,i),(y,j),(z,k),by simp [pair,a,b]⟩

theorem Single.rot (u : Single S) : Single (rotate S) := by
  obtain ⟨x,y,z,a⟩ := u
  exact ⟨y,z,x,a⟩

theorem Single.product (u : Single S) (n : Nat) : Single (power S n) := by
  obtain ⟨x,y,z,a⟩ := u
  refine ⟨fun _ => x,fun _ => y,fun _ => z,?_⟩
  simp only [power,a]
  induction n with
  | zero => rfl
  | succ n ih => rw [Tensor.product,ih,Int.mul_one]

theorem Single.ordinary {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    Single (mulForm a b) :=
  ⟨⟨0,ha⟩,⟨0,hb⟩,⟨0,by omega⟩,rfl⟩

theorem Single.final {q r s t a b c : Nat} (u : Single S) (pq : 0 < q)
    (hr : b ≤ r) (hs : a ≤ s) (ht : c ≤ t) :
    Nonempty (Select (frame q r s t S) (rectangle a b c)) := by
  obtain ⟨x,y,z,h⟩ := u
  let i : Fin q := ⟨0,pq⟩
  refine ⟨(frameShrink S hr hs ht q).thenSel
    ⟨fun p => (i,p.1,p.2,x),fun p => (i,p.1,p.2,y),fun p => (i,p.2,p.1,z),?_⟩⟩
  intro j k l
  simp only [frame,rectangle,h]
  grind

namespace Schedule
variable (D : Schedule)

def rise : Nat → Nat → Nat
  | 0, l => l
  | n+1, l => rise n (D.up l)

def stages (n l q : Nat) (hq : D.demand ∣ q) :
    Step (frame (8^n*q) D.ux D.uy D.uz (D.start (D.rise n l)))
      (frame q (D.ux*D.bx^n) (D.uy*D.byDim^n) (D.uz*D.bz^n) (D.start l)) := by
  induction n generalizing q l with
  | zero =>
    rw [rise,Nat.pow_zero,Nat.pow_zero,Nat.pow_zero,Nat.pow_zero,
      Nat.one_mul,Nat.mul_one,Nat.mul_one,Nat.mul_one]
    exact (Select.refl _).step
  | succ n ih =>
    have p := ih (D.up l) (8*q) (Nat.dvd_trans hq (Nat.dvd_mul_left _ _))
    have a := p.trans (D.round l (D.bx^n) (D.byDim^n) (D.bz^n) hq)
    rw [rise,Nat.pow_succ 8,Nat.mul_assoc]
    exact a.select (frameShrink _ (fits _ _ n) (fits _ _ n) (fits _ _ n) _)

theorem start_one : Single (D.start 1) := by
  have y := Nat.mul_pos D.py (Nat.lt_trans (Nat.zero_lt_succ 0) (D.up_gt 1))
  have px := Nat.mul_pos D.px (Nat.zero_lt_succ 0)
  have py := Nat.mul_pos D.py (Nat.zero_lt_succ 0)
  have pz := Nat.mul_pos D.pz (Nat.zero_lt_succ 0)
  exact (((Single.ordinary px py).product D.k).mul
    ((Single.ordinary pz px).rot.product D.j)).mul
      ((Single.ordinary y pz).rot.rot.product D.i)

theorem simulation (n : Nat) {a b c : Nat}
    (ha : a ≤ D.byDim^n) (hb : b ≤ D.bx^n) (hc : c ≤ D.bz^n) :
    Nonempty (Step (frame (8^n*D.demand) D.ux D.uy D.uz (D.start (D.rise n 1)))
      (rectangle a b c)) := by
  obtain ⟨i,j,k⟩ := D.cost_pos
  obtain ⟨R⟩ := D.start_one.final D.demand_pos
    (Nat.le_trans hb (Nat.le_mul_of_pos_left _ i))
    (Nat.le_trans ha (Nat.le_mul_of_pos_left _ j))
    (Nat.le_trans hc (Nat.le_mul_of_pos_left _ k))
  exact ⟨(D.stages n 1 D.demand (Nat.dvd_refl _)).select R⟩

end Schedule
end MSSC.Pack
