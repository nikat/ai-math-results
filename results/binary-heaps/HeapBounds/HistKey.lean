import HeapBounds.SerialMoments

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! A lossless integer address for every ordered size-31 state. -/
def r3 : triple.S → ℕ
  | .inl _ => 0
  | .inr _ => 1

def pair (b i j : ℕ) := b*i+j

def addr {n v c p : ℕ} (a : Level n v c p) (b : ℕ)
    (k : a.S → ℕ) (g : a.Pending → ℕ) : a.Next → ℕ
  | .inl (.d x y) => pair b (k x) (k y)
  | .inl (.e i x y) => pair b ((1+i.toNat)*b + k (.inl x)) (k y)
  | .inr (.u x y) => pair b (3*b + k x) (k y)
  | .inr (.q x y) => pair b (4*b + g x) (k y)

def r7 := addr triple 2 r3 (fun _ => 0)
def p7 (x : seven.Pending) := pair 2 (r3 x.1) (r3 x.2)
def r15 := addr seven 20 r7 p7
def p15 (x : fifteen.Pending) := pair 20 (r7 x.1) (r7 x.2)
def key := addr fifteen 2000 r15 p15

theorem pair_inj {b i j i' j' : ℕ} (hj : j < b) (hj' : j' < b)
    (h : pair b i j = pair b i' j') : i = i' ∧ j = j' := by
  have e : i = i' := by
    rcases lt_trichotomy i i' with hl|he|hg
    · have t := Nat.mul_le_mul_left b hl
      unfold pair at h
      rw [Nat.mul_succ] at t
      omega
    · exact he
    · have t := Nat.mul_le_mul_left b hg
      unfold pair at h
      rw [Nat.mul_succ] at t
      omega
  exact ⟨e,by subst i'; exact Nat.add_left_cancel h⟩

theorem addr_bound {n v c p : ℕ} {a : Level n v c p} {b : ℕ}
    {k : a.S → ℕ} {g : a.Pending → ℕ}
    (hk : ∀ x, k x < b) (hg : ∀ x, g x < b) (x : a.Next) :
    addr a b k g x < b*(5*b) := by
  have r (i j : ℕ) (hi : i < 5*b) (hj : j < b) : pair b i j < b*(5*b) := by
    have t := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ] at t
    unfold pair
    omega
  rcases x with (⟨x,y⟩|⟨i,x,y⟩)|(⟨x,y⟩|⟨x,y⟩)
  · exact r _ _ (by have := hk x; omega) (hk y)
  · apply r _ _ _ (hk y)
    have := hk (.inl x)
    cases i <;> simp <;> omega
  · exact r _ _ (by have := hk x; omega) (hk y)
  · exact r _ _ (by have := hg x; omega) (hk y)

theorem addr_inj {n v c p : ℕ} {a : Level n v c p} {b : ℕ}
    {k : a.S → ℕ} {g : a.Pending → ℕ}
    (hk : ∀ x, k x < b) (hg : ∀ x, g x < b)
    (ik : Function.Injective k) (ig : Function.Injective g) :
    Function.Injective (addr a b k g) := by
  intro t u h
  rcases t with (⟨x,y⟩|⟨i,x,y⟩)|(⟨x,y⟩|⟨x,y⟩) <;>
    rcases u with (⟨x',y'⟩|⟨j,x',y'⟩)|(⟨x',y'⟩|⟨x',y'⟩)
  all_goals
    simp only [addr] at h
    obtain ⟨a1,a2⟩ := pair_inj (hk y) (hk y') h
    have e := ik a2
    subst y'
    first | have l := hk x | have l := hk (.inl x) | have l := hg x
    first | have r := hk x' | have r := hk (.inl x') | have r := hg x'
    try cases i
    all_goals try cases j
    all_goals
      try simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero,one_mul] at a1
      first
      | omega
      | have e : x = x' := ik (by omega)
        subst x'; rfl
      | have e : x = x' := Sum.inl.inj (ik (by omega))
        subst x'; rfl
      | have e : x = x' := ig (by omega)
        subst x'; rfl

theorem b3 (x : triple.S) : r3 x < 2 := by cases x <;> simp [r3]
theorem i3 : Function.Injective r3 := by
  rintro (x|x) (y|y) e <;> cases x <;> cases y <;> first | rfl | contradiction

theorem b7 (x : seven.S) : r7 x < 20 :=
  addr_bound (a:=triple) (g:=fun _ => 0) b3 (fun _ => by decide) x
theorem i7 : Function.Injective r7 :=
  addr_inj (a:=triple) (g:=fun _ => 0) b3 (fun _ => by decide) i3 (by intro x y _; cases x; cases y; rfl)
theorem p7b (x : seven.Pending) : p7 x < 20 := by
  unfold p7 pair
  have := b3 x.1
  have := b3 x.2
  omega
theorem p7i : Function.Injective p7 := by
  intro x y e
  unfold p7 at e
  obtain ⟨a,b⟩ := pair_inj (b3 x.2) (b3 y.2) e
  exact Prod.ext (i3 a) (i3 b)

theorem b15 (x : fifteen.S) : r15 x < 2000 := addr_bound (a:=seven) b7 p7b x
theorem i15 : Function.Injective r15 := addr_inj (a:=seven) b7 p7b i7 p7i
theorem p15b (x : fifteen.Pending) : p15 x < 2000 := by
  unfold p15 pair
  have := b7 x.1
  have := b7 x.2
  omega
theorem p15i : Function.Injective p15 := by
  intro x y e
  unfold p15 at e
  obtain ⟨a,b⟩ := pair_inj (b7 x.2) (b7 y.2) e
  exact Prod.ext (i7 a) (i7 b)
theorem key_inj : Function.Injective key := addr_inj (a:=fifteen) b15 p15b i15 p15i

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
