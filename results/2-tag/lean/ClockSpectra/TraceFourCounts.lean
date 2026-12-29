import ClockSpectra.TraceCounts

/-!
# Further section congruences for the one/four pair

The first coordinate of each section counts upper A tokens. Its
restriction depends only on the split of the four A's in the B rule.
Even q corresponds to odd v=q+3.
-/

namespace ClockSpectra.Trace.Four

def Steps (H : Family) (u v : Nat) (s : Side) : Prop :=
  ∀ k l m, H k l m → ∃ x y z w t : Nat,
    H x y t ∧ H z w t ∧ x+z = 4*l ∧ y+w = k ∧
    2*t = m+u*k+v*l ∧ s k l x y ∧ s k l z w

def odd : Side := fun _ l x _ => x%2 = l%2
def concentrated : Side := fun _ _ x _ => x%4 = 0
def equal : Side := fun _ l x _ => x = 2*l

variable {H : Family} {s : Side} {u v k l m : Nat}

theorem parity (h : Steps H u v s) (hw : H k l m) :
    (m+(u%2)*k+(v%2)*l)%2 = 0 := by
  obtain ⟨x,y,z,w,t,_,_,_,_,he,_⟩ := h _ _ _ hw
  have := m2 u k
  have := m2 v l
  omega

theorem left_even (h : Steps H u v s) (hv : v%2 = 1) (hw : H k l m) :
    k%2 = 0 := by
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,_,_⟩ := h _ _ _ hw
  have h1 := parity h hx
  have h2 := parity h hz
  rcases (show u%2=0 ∨ u%2=1 by omega) with hu|hu <;>
    rw [hu,hv] at h1 h2 <;> omega

theorem odd_split (h : Steps H u v odd) (hw : H k l m) : m%2 = 0 := by
  have hm := parity h hw
  obtain ⟨x,y,z,w,t,hx,hz,ha,hb,_,hs,hs'⟩ := h _ _ _ hw
  unfold odd at hs hs'
  rcases (show v%2=0 ∨ v%2=1 by omega) with hv|hv
  · rw [hv] at hm
    rcases (show u%2=0 ∨ u%2=1 by omega) with hu|hu
    · rw [hu] at hm; omega
    rw [hu] at hm
    have ht (i j n) (hi : H i j n) (r) (he : 2*r = n+u*i+v*j) : r%2 = j%2 := by
      obtain ⟨a,b,_,_,t,hw,_,_,_,he',hs,_⟩ := h _ _ _ hi
      have h1 := parity h hw
      rw [hu,hv] at h1
      unfold odd at hs
      omega
    have eq {i j n} (hi : H i j n) : (2*j + (v%4)*i + 2*i)%4 = 0 := by
      obtain ⟨a,b,c,d,r,h₁,h₂,h₃,h₄,he,_⟩ := h _ _ _ hi
      obtain ⟨_,_,_,_,f,_,_,_,_,hf,_⟩ := h _ _ _ h₁
      obtain ⟨_,_,_,_,g,_,_,_,_,hg,_⟩ := h _ _ _ h₂
      have := ht _ _ _ hi _ he
      have := ht _ _ _ h₁ _ hf
      have := ht _ _ _ h₂ _ hg
      have ua : u*a+u*c = 4*(u*j) := by rw [← Nat.mul_add,h₃,Nat.mul_left_comm]
      have vb : v*b+v*d = v*i := by rw [← Nat.mul_add,h₄]
      have := m4 v i
      omega
    have hm' := eq hw
    have h1 := eq hx
    have h2 := eq hz
    rcases (show v%4=0 ∨ v%4=2 by omega) with he|he <;>
      rw [he] at hm' h1 h2 <;> omega
  · have := left_even h hv hw
    have := left_even h hv hx
    rcases (show u%2=0 ∨ u%2=1 by omega) with hu|hu <;> rw [hu,hv] at hm <;> omega

theorem concentrated_case (h : Steps H u v concentrated) (hv : v%2 = 0)
    (hw : H k l m) : m%2 = 0 := by
  have hm := parity h hw
  rw [hv] at hm
  rcases (show u%2=0 ∨ u%2=1 by omega) with hu|hu
  · rw [hu] at hm; omega
  rw [hu] at hm
  by_cases he : k%2 = 0
  · omega
  have first {i j n} (hi : H i j n) : (n+u*i+v*j)%4 = 0 := by
    obtain ⟨a,b,_,_,t,ha,_,_,_,ht,hs,_⟩ := h _ _ _ hi
    have hh := parity h ha
    rw [hu,hv] at hh
    unfold concentrated at hs
    omega
  have level {i j n} (hi : H i j n) (ha : i%4 = 0) : (n+(v%4)*j)%4 = 0 := by
    have := first hi
    have := m4 v j
    have hdiv : 4 ∣ u*i := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero ha) _
    have := Nat.mod_eq_zero_of_dvd hdiv
    omega
  obtain ⟨x,y,z,w,t,hx,hz,_,hb,_,hs,hs'⟩ := h _ _ _ hw
  unfold concentrated at hs hs'
  have h₁ := level hx hs
  have h₂ := level hz hs'
  have hv' : v%4 = 0 := by
    rcases (show v%4=0 ∨ v%4=2 by omega) with h'|h'
    · exact h'
    · rw [h'] at h₁ h₂
      omega
  have second {i j n} (hi : H i j n) : (n+u*i+v*j)%8 = 0 := by
    obtain ⟨a,b,_,_,t,ha,_,_,_,ht,hs,_⟩ := h _ _ _ hi
    have hh := level ha hs
    rw [hv'] at hh
    omega
  have aux {i j n} (hi : H i j n) (ha : i%4 = 0) : j%2 = 0 := by
    obtain ⟨a,b,c,d,r,hf,hg,h₃,h₄,_,hf',hg'⟩ := h _ _ _ hi
    unfold concentrated at hf' hg'
    have hodd (s) (hs : s%4=0) : (u*s)%8 = s%8 := by
      have h1 : u = 2*(u/2)+1 := by omega
      have h2 : s = 4*(s/4) := by omega
      have eq : u*s = 8*((u/2)*(s/4)) + s := by
        calc
          u*s = (2*(u/2)+1)*s := congrArg (fun x => x*s) h1
          _ = 2*(u/2)*s + s := by rw [Nat.add_mul,Nat.one_mul]
          _ = 2*(u/2)*(4*(s/4)) + s := by exact congrArg (fun x => 2*(u/2)*x+s) h2
          _ = _ := by grind only
      omega
    have hdiv : v*b + v*d = 16*((v/4)*(i/4)) := by
      have he₁ : v = 4*(v/4) := by omega
      have he₂ : i = 4*(i/4) := by omega
      rw [← Nat.mul_add,h₄]
      grind
    have hbb : v*b = 4*((v/4)*b) := by
      rw [← Nat.mul_assoc,show 4*(v/4) = v by omega]
    have := second hf
    have := second hg
    have := hodd a hf'
    have := hodd c hg'
    omega
  have := aux hx hs
  have := aux hz hs'
  omega

