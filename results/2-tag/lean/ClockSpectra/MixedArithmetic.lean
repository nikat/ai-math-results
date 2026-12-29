import ClockSpectra.TraceCounts

/-!
# A dyadic argument for mixed stripes in both balanced incidence types

F is additive across the two children of every identity. The difference
of the child values is a linear combination of two displacements with
parities l and k. Divide all coefficients and F by two until at least
one coefficient is odd. The resulting parity relation passes to both
children and forces the two source counts to be even.
-/
namespace ClockSpectra.Trace.Mixed
abbrev Stat := Nat → Nat → Nat → Int

def Law (H : Family) (eq : Bool) (F : Stat) (a b : Int) : Prop :=
  ∀ k l m, H k l m → ∃ (x y z w t : Nat) (d e : Int),
    H x y t ∧ H z w t ∧ (x+y)%2 = k%2 ∧
    (if eq then x+z=k+l ∧ y+w=k+l else x+z=2*l ∧ y=k ∧ w=k) ∧
    F x y t + F z w t = F k l m ∧ F x y t - F z w t = a*d+b*e ∧
    d%2 = (l:Int)%2 ∧ e%2 = (k:Int)%2

variable {H : Family} {eq : Bool} {F : Stat} {a b : Int}

theorem half (h : Law H eq F a b) (ha : a%2=0) (hb : b%2=0) :
    Law H eq (fun k l m => F k l m / 2) (a/2) (b/2) := by
  have dv (k l m) (hm : H k l m) : F k l m % 2 = 0 := by
    obtain ⟨x,y,z,w,t,d,e,_,_,_,_,he,hd,_⟩ := h k l m hm
    have he' : a*d+b*e = 2*(a/2*d+b/2*e) := by grind
    omega
  intro k l m hm
  obtain ⟨x,y,z,w,t,d,e,hl,hr,hs,ht,he,hd,hd',he'⟩ := h k l m hm
  have hp : a*d+b*e = 2*(a/2*d+b/2*e) := by grind
  have := dv _ _ _ hl
  have := dv _ _ _ hr
  exact ⟨x,y,z,w,t,d,e,hl,hr,hs,ht,by dsimp;omega,by dsimp;omega,hd',he'⟩

theorem parity (h : Law H eq F a b) (k l m) (hm : H k l m) :
    F k l m % 2 =
      ((if a%2=1 then (l:Int) else 0) + (if b%2=1 then (k:Int) else 0))%2 := by
  obtain ⟨x,y,z,w,t,d,e,_,_,_,_,he,hd,hl,hk⟩ := h k l m hm
  have hp : (a*d+b*e)%2 = ((a%2)*(d%2)+(b%2)*(e%2))%2 := by
    rw [Int.add_emod,Int.mul_emod,Int.mul_emod b,←Int.add_emod]
  rw [hl,hk] at hp
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h1|h1 <;>
    rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h2|h2 <;>
    simp [h1,h2] at hp ⊢ <;> omega

theorem force {a b : Int} {F : Stat} (h : Law H eq F a b) (ha : 0 < a) (hb : eq = false → b = 0) :
    ∀ k l m, H k l m → k%2=0 ∧ l%2=0 := by
  by_cases even : a%2=0 ∧ b%2=0
  · exact force (half h even.1 even.2) (by omega) (fun he => by rw [hb he];rfl)
  have first (k l m) (hm : H k l m) :
      (if eq then (if b%2=1 then l else 0)+(if a%2=1 then k else 0) else l)%2=0 := by
    obtain ⟨x,y,z,w,t,d,e,hl,hr,_,ht,he,_⟩ := h _ _ _ hm
    have h1 := parity h _ _ _ hl
    have h2 := parity h _ _ _ hr
    have h3 := parity h _ _ _ hm
    cases eq <;> by_cases ax : a%2 = 1 <;> by_cases bx : b%2 = 1 <;>
      simp [ax,bx] at ht h1 h2 h3 hb ⊢ <;> omega
  intro k l m hm
  obtain ⟨x,y,z,w,t,d,e,hl,hr,hs,ht,_⟩ := h _ _ _ hm
  have h1 := first _ _ _ hl
  have h2 := first _ _ _ hr
  have h3 := first _ _ _ hm
  cases eq <;> by_cases ax : a%2 = 1 <;> by_cases bx : b%2 = 1 <;>
    simp [ax,bx] at ht h1 h2 h3 hb <;> omega
termination_by a.toNat
decreasing_by omega

theorem length_even {u v k l m : Nat} (g : k%2=0 ∧ l%2=0) {t : Nat}
    (h : 2*t=m+u*k+v*l) : m%2=0 := by
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero g.1
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero g.2
  have : u*k+v*l=2*(u*a+v*b) := by grind
  omega

end ClockSpectra.Trace.Mixed
