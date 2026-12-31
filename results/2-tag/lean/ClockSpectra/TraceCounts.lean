import Std

/-!
# Small congruences for the mixed critical pairs

Here H k l m holds for an identity of token length m with k copies of A
and l copies of B. Its two sections have the same token length t. They
are both identities, their total length is m+uk+vl, and their source
coordinates sum to (k+bl,ak). The two mixed pairs have (a,b)=(1,2) or
(2,1). We use no information about the number of copying letters other
than these equations.

If the two copies are in a single stripe, the parity of the section
length is additive on the two child count pairs. The resulting congruence
modulo four and D² = D + 2I for the source counts suffice for both matrices.
-/
namespace ClockSpectra.Trace

abbrev Family := Nat → Nat → Nat → Prop
abbrev Side := Nat → Nat → Nat → Nat → Prop

def Layer (H G : Family) (a b u v : Nat) (s : Side) : Prop :=
  ∀ k l m, H k l m → ∃ x y z w t : Nat,
    G x y t ∧ G z w t ∧ x+z = k+b*l ∧ y+w = a*k ∧
    2*t = m+u*k+v*l ∧ s k l x y ∧ s k l z w

abbrev Steps (H : Family) := Layer H H

/-- Level d+1 supplies both children at level d. Constant families model
full stream identities. Other instances need only fix a finite prefix. -/
def Tower (F : Nat → Family) (a b u v : Nat) (s : Side) :=
  ∀ d, Layer (F (d+1)) (F d) a b u v s

variable {F : Nat → Family} {d : Nat} {H G : Family} {s : Side} {a b u v k l m : Nat}

theorem even (h : Layer H G a b u v s) (hw : H k l m) :
    (m+u*k+v*l)%2 = 0 := by
  obtain ⟨_,_,_,_,t,_,_,_,_,he,_⟩ := h _ _ _ hw
  omega

theorem relation_two (h : Tower F a b u v s) (hw : F (d+2) k l m) :
    (u*(k+b*l)+v*(a*k))%2 = 0 := by
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,_,_⟩ := h (d+1) _ _ _ hw
  have h1 := even (h d) hx
  have h2 := even (h d) hz
  rw [← ha,← hb,Nat.mul_add,Nat.mul_add]
  omega

theorem m2 (u k : Nat) : (u*k)%2 = ((u%2)*k)%2 := by
  rw [Nat.mul_mod u k,Nat.mul_mod (u%2) k,Nat.mod_mod]

theorem m4 (u k : Nat) : (u*k)%4 = ((u%4)*k)%4 := by
  rw [Nat.mul_mod u k,Nat.mul_mod (u%4) k,Nat.mod_mod]

def pairedA (σ : Bool) : Side :=
  fun k _ x y => (x+y)%2 = if σ then k%2 else 0
def pairedB : Side := fun _ _ _ y => y%2 = 0

def Descent (F : Nat → Family) (d a b u v : Nat) :=
  (∀ {k l m}, F (d+3) k l m → (u*(k+b*l)+v*(a*k))%4 = 0) ∧
  (∀ {k l m}, F (d+4) k l m → m%2 = 0)

/-- Write R = (u,v) D (k,l)ᵀ. If the common section length t has
parity zero or the parity of k (with b = 2), then R is a multiple
of four. Apply this also to both children, using D² = D + 2I. -/
theorem parity_descent (h : Tower F a b u v s) (hab : a*b = 2)
    (σ : Bool) (hb : σ = true → b = 2)
    (ht : ∀ e i j n, F (d+e+2) i j n → ∀ r, 2*r = n+u*i+v*j → r%2 = if σ then i%2 else 0)
    : Descent F d a b u v := by
  have four (e) {i j n} (hi : F (d+e+3) i j n) : (u*(i+b*j)+v*(a*i))%4 = 0 := by
    obtain ⟨x,y,z,w,t,hx,hz,ha,he,hr,_⟩ := h (d+e+2) _ _ _ hi
    obtain ⟨_,_,_,_,f,_,_,_,_,hf,_⟩ := h (d+e+1) _ _ _ hx
    obtain ⟨_,_,_,_,g,_,_,_,_,hg,_⟩ := h (d+e+1) _ _ _ hz
    have ht' := ht (e+1) _ _ _ hi t hr
    have hf' := ht e _ _ _ hx f hf
    have hg' := ht e _ _ _ hz g hg
    rw [← ha,← he,Nat.mul_add,Nat.mul_add]
    cases σ <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,forall_const] <;> omega
  refine ⟨fun hi => four 0 hi, ?_⟩
  intro k l m hw
  obtain ⟨x,y,z,w,t,hx,hz,ha,he,hr,_⟩ := h (d+3) _ _ _ hw
  have sum : (u*(x+b*y)+v*(a*x))+(u*(z+b*w)+v*(a*z)) =
      (u*(k+b*l)+v*(a*k))+2*(u*k+v*l) := by grind
  have := four 0 hx
  have := four 0 hz
  have := four 1 hw
  omega

theorem paired_first {σ : Bool} (h : Tower F 1 2 u v (pairedA σ))
    (depth : d=1 ∨ u%2=v%2) : Descent F d 1 2 u v := by
  apply parity_descent h (by decide) (σ && v%2 == 1) (fun _ => rfl)
  intro e i j n hi r hr
  obtain ⟨x,y,_,_,t,hx,_,_,_,he,hs,_⟩ := h (d+e+1) _ _ _ hi
  have ht := even (h (d+e)) hx
  have hy : r%2 = (v*(x+y))%2 := by
    rw [Nat.mul_add]
    rcases depth with rfl|hvv
    · rw [Nat.add_comm 1 e] at hx
      have rel := relation_two h hx
      rw [Nat.mul_add,Nat.mul_left_comm u 2,Nat.one_mul] at rel
      omega
    · have hxe : (u*x)%2 = (v*x)%2 := by rw [m2,hvv,← m2]
      omega
  unfold pairedA at hs
  rw [hy,Nat.mul_mod,hs]
  cases σ <;> simp
  rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with hv|hv <;> rw [Nat.mul_mod,hv] <;> simp

theorem paired_second (h : Tower F 2 1 u v pairedB)
    (depth : d=1 ∨ u%2=0) : Descent F d 2 1 u v := by
  apply parity_descent h (by decide) false (by simp)
  intro e i j n hi r hr
  obtain ⟨x,y,_,_,t,hx,_,_,_,he,hs,_⟩ := h (d+e+1) _ _ _ hi
  have ht := even (h (d+e)) hx
  unfold pairedB at hs
  have hu : (u*y)%2 = 0 := by rw [Nat.mul_mod,hs]; simp
  have hv : (v*y)%2 = 0 := by rw [Nat.mul_mod,hs]; simp
  simp only [Bool.false_eq_true,ite_false]
  rcases depth with rfl|hu0
  · rw [Nat.add_comm 1 e] at hx
    have rel := relation_two h hx
    rw [Nat.one_mul,Nat.mul_add,Nat.mul_left_comm v 2] at rel
    omega
  · have hux : (u*x)%2 = 0 := by rw [Nat.mul_mod,hu0]; simp
    omega

theorem first_same {σ : Bool} (h : Steps H 1 2 u v (pairedA σ)) (hw : H k l m) :
    m%2 = 0 := (paired_first (F := fun _ => H) (fun _ => h) (Or.inl rfl)).2 hw

theorem second_same (h : Steps H 2 1 u v pairedB) (hw : H k l m) :
    m%2 = 0 := (paired_second (F := fun _ => H) (fun _ => h) (Or.inl rfl)).2 hw

end ClockSpectra.Trace
