import Std

/-!
# Small congruences for the mixed critical pairs

Here H k l m holds for an identity of token length m with k copies of A
and l copies of B. Its two sections have the same token length t. They
are both identities, their total length is m+uk+vl, and their source
coordinates sum to (k+bl,ak). The two mixed pairs have (a,b)=(1,2) or
(2,1). We use no information about the number of copying letters other
than these equations.

If the repeated source occurs in a single stripe, two successive parity
tests and one lifting step modulo four exclude every odd identity.
-/
namespace ClockSpectra.Trace

abbrev Family := Nat → Nat → Nat → Prop
abbrev Side := Nat → Nat → Nat → Nat → Prop

def Steps (H : Family) (a b u v : Nat) (s : Side) : Prop :=
  ∀ k l m, H k l m → ∃ x y z w t : Nat,
    H x y t ∧ H z w t ∧ x+z = k+b*l ∧ y+w = a*k ∧
    2*t = m+u*k+v*l ∧ s k l x y ∧ s k l z w

variable {H : Family} {s : Side} {a b u v k l m : Nat}

theorem even (h : Steps H a b u v s) (hw : H k l m) :
    (m+u*k+v*l)%2 = 0 := by
  obtain ⟨_,_,_,_,t,_,_,_,_,he,_⟩ := h _ _ _ hw
  omega

theorem relation_two (h : Steps H a b u v s) (hw : H k l m) :
    (u*(k+b*l)+v*(a*k))%2 = 0 := by
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,_,_⟩ := h _ _ _ hw
  have h1 := even h hx
  have h2 := even h hz
  rw [← ha,← hb,Nat.mul_add,Nat.mul_add]
  omega

/-- A common parity formula for both sections gives the same homogeneous
relation modulo four. The parity formula must be additive on the total
source coordinates mod two. -/
theorem relation_four (h : Steps H a b u v s) (hw : H k l m)
    (ht : ∀ i j n, H i j n → ∀ r, 2*r = n+u*i+v*j → r%2 = 0) :
    (u*(k+b*l)+v*(a*k))%4 = 0 := by
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,he,_⟩ := h _ _ _ hw
  obtain ⟨_,_,_,_,f,_,_,_,_,hf,_⟩ := h _ _ _ hx
  obtain ⟨_,_,_,_,g,_,_,_,_,hg,_⟩ := h _ _ _ hz
  have ht' := ht _ _ _ hw t he
  have hf' := ht _ _ _ hx f hf
  have hg' := ht _ _ _ hz g hg
  rw [← ha,← hb,Nat.mul_add,Nat.mul_add]
  omega

theorem relation_four_first (h : Steps H 1 2 u v s) (hw : H k l m)
    (ht : ∀ i j n, H i j n → ∀ r, 2*r = n+u*i+v*j → r%2 = i%2) :
    (u*(k+2*l)+v*(1*k))%4 = 0 := by
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,he,_⟩ := h _ _ _ hw
  obtain ⟨_,_,_,_,f,_,_,_,_,hf,_⟩ := h _ _ _ hx
  obtain ⟨_,_,_,_,g,_,_,_,_,hg,_⟩ := h _ _ _ hz
  have ht' := ht _ _ _ hw t he
  have hf' := ht _ _ _ hx f hf
  have hg' := ht _ _ _ hz g hg
  rw [← ha,← hb,Nat.mul_add,Nat.mul_add]
  omega

theorem m2 (u k : Nat) : (u*k)%2 = ((u%2)*k)%2 := by
  rw [Nat.mul_mod u k,Nat.mul_mod (u%2) k,Nat.mod_mod]

theorem m4 (u k : Nat) : (u*k)%4 = ((u%4)*k)%4 := by
  rw [Nat.mul_mod u k,Nat.mul_mod (u%4) k,Nat.mod_mod]

theorem even_u (h : Steps H a b u v s) (hw : H k l m) :
    (m + (u%2)*k + (v%2)*l)%2 = 0 := by
  have := even h hw
  have := m2 u k
  have := m2 v l
  omega

theorem rel_two (h : Steps H a b u v s) (hw : H k l m) :
    ((u%2)*(k+b*l)+(v%2)*(a*k))%2 = 0 := by
  have := relation_two h hw
  have := m2 u (k+b*l)
  have := m2 v (a*k)
  omega

theorem rel_four (hr : (u*(k+b*l)+v*(a*k))%4 = 0) :
    ((u%4)*(k+b*l)+(v%4)*(a*k))%4 = 0 := by
  have := m4 u (k+b*l)
  have := m4 v (a*k)
  omega

def pairedA (σ : Bool) : Side :=
  fun k _ x y => (x+y)%2 = if σ then k%2 else 0
def pairedB : Side := fun _ _ _ y => y%2 = 0


private theorem mod4_values (n : Nat) (i : Nat) (h : n%2 = i) :
    n%4 = i ∨ n%4 = i+2 := by omega

theorem first_same {σ : Bool} (h : Steps H 1 2 u v (pairedA σ)) (hw : H k l m) :
    m%2 = 0 := by
  have hm := even_u h hw
  rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with hv|hv
  · have hh := rel_two h hw
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with hu|hu <;>
      rw [hu,hv] at hm hh <;> omega
  rw [hv] at hm
  rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with hu|hu
  · rw [hu] at hm
    have k2 {i j n} (hi : H i j n) : i%2 = 0 := by
      have hh := rel_two h hi
      rw [hu,hv] at hh
      omega
    have ht (i j n) (hi : H i j n) (r) (he : 2*r = n+u*i+v*j) : r%2 = 0 := by
      obtain ⟨x,y,_,_,t,hx,_,_,_,he',hs,_⟩ := h _ _ _ hi
      have h1 := even_u h hx
      rw [hu,hv] at h1
      have h2 := k2 hx
      have h3 := k2 hi
      unfold pairedA at hs
      split at hs <;> omega
    have k4 {i j n} (hi : H i j n) : i%4 = 0 := by
      have hh := rel_four (relation_four h hi ht)
      rcases mod4_values u _ hu with hf|hf <;>
        rcases mod4_values v _ hv with hg|hg <;> rw [hf,hg] at hh <;> omega
    obtain ⟨x,y,z,w,t,hx,hz,ha,_,_⟩ := h _ _ _ hw
    have := k4 hw
    have := k4 hx
    have := k4 hz
    omega
  · rw [hu] at hm
    have ht (i j n) (hi : H i j n) (r) (he : 2*r = n+u*i+v*j) :
        r%2 = if σ then i%2 else 0 := by
      obtain ⟨x,y,_,_,t,hx,_,_,_,he',hs,_⟩ := h _ _ _ hi
      have h1 := even_u h hx
      rw [hu,hv] at h1
      unfold pairedA at hs
      omega
    have h4 {i j n} (hi : H i j n) :
        ((u%4)*(i+2*j)+(v%4)*(1*i))%4 = 0 := by
      apply rel_four
      cases σ
      · exact relation_four h hi ht
      · exact relation_four_first h hi ht
    obtain ⟨x,y,z,w,t,hx,hz,_,hb,_⟩ := h _ _ _ hw
    have h1 := h4 hw
    have h2 := h4 hx
    have h3 := h4 hz
    rcases mod4_values u _ hu with hf|hf <;>
      rcases mod4_values v _ hv with hg|hg <;> rw [hf,hg] at h1 h2 h3 <;> omega

theorem second_same (h : Steps H 2 1 u v pairedB) (hw : H k l m) :
    m%2 = 0 := by
  have hm := even_u h hw
  by_cases he : u%2 = v%2
  · have hh := rel_two h hw
    rw [he] at hh hm
    rcases (show v%2=0 ∨ v%2=1 by omega) with hv|hv <;> rw [hv] at hm hh <;> omega
  have ht (i j n) (hi : H i j n) (r) (he' : 2*r = n+u*i+v*j) : r%2 = 0 := by
    obtain ⟨x,y,_,_,t,hx,_,_,_,he'',hs,_⟩ := h _ _ _ hi
    have h1 := even_u h hx
    have h2 := rel_two h hx
    unfold pairedB at hs
    rcases (show u%2=0 ∨ u%2=1 by omega) with hu|hu <;>
      rcases (show v%2=0 ∨ v%2=1 by omega) with hv|hv <;> rw [hu,hv] at h1 h2 <;> omega
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,_,hs,hs'⟩ := h _ _ _ hw
  unfold pairedB at hs hs'
  have h1 := rel_four (relation_four h hw ht)
  have h2 := rel_four (relation_four h hx ht)
  have h3 := rel_four (relation_four h hz ht)
  rcases (show (u%2=0 ∧ v%2=1) ∨ (u%2=1 ∧ v%2=0) by omega) with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    rw [hu,hv] at hm <;>
    rcases mod4_values u _ hu with hf|hf <;>
    rcases mod4_values v _ hv with hg|hg <;> rw [hf,hg] at h1 h2 h3 <;> omega

end ClockSpectra.Trace
