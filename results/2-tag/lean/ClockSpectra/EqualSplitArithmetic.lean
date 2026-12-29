import ClockSpectra.TraceLattice

/-! Dyadic descent for the equal-incidence pair with split rows.
The source counts in the two children are exchanged. A discrepancy
is additive over the children, whose difference is a multiple of the
gap between the row lengths. -/
namespace ClockSpectra.EqualSplit
open Trace

def Steps (H : Family) (u v : Nat) : Prop :=
  ∀ k l m, H k l m → ∃ x y t : Nat,
    H x y t ∧ H y x t ∧ x+y = k+l ∧ 2*t = m+u*k+v*l

def Law (H : Family) (F : Statistic) (a : Int) : Prop :=
  ∀ k l m, H k l m → ∃ x y t : Nat,
    H x y t ∧ H y x t ∧ x+y = k+l ∧
    F x y t + F y x t = F k l m ∧ F x y t - F y x t = a*((y:Int)-x)

variable {H : Family} {u v k l m : Nat} {F : Statistic} {a : Int}

def discrepancy (u v : Nat) : Statistic :=
  fun k l m => (m:Int) - (v:Int)*k - (u:Int)*l

theorem Steps.law (h : Steps H u v) :
    Law H (discrepancy u v) ((v:Int)-u) := by
  intro k l m hh
  obtain ⟨x,y,t,hx,hy,hs,ht⟩ := h k l m hh
  have hs' := congrArg Int.ofNat hs
  have ht' := congrArg Int.ofNat ht
  refine ⟨x,y,t,hx,hy,hs,?_,?_⟩ <;> unfold discrepancy <;> grind

theorem Law.zero (h : Law H F 0) (hh : H k l m) : F k l m = 0 := by
  apply dyadic_zero H F F _ hh
  intro i j n hi
  obtain ⟨x,y,t,hx,hy,_,hs,hd⟩ := h _ _ _ hi
  rw [Int.zero_mul] at hd
  exact ⟨x,y,y,x,t,hx,hy,by omega,hs.symm⟩

theorem Steps.constant (h : Steps H u u) (hh : H k l m) : m = u*(k+l) := by
  have ht := h.law
  rw [Int.sub_self] at ht
  have he := ht.zero hh
  unfold discrepancy at he
  grind

theorem Law.parity (h : Law H F a) (hh : H k l m) :
    F k l m % 2 = (a%2 * (((k:Int)+l)%2))%2 := by
  obtain ⟨x,y,t,_,_,hs,hp,hd⟩ := h _ _ _ hh
  have he : ((y:Int)-x)%2 = ((k:Int)+l)%2 := by omega
  rw [← he,← Int.mul_emod,← hd];omega

theorem Law.half (h : Law H F a) (ha : a%2=0) :
    Law H (fun k l m => F k l m / 2) (a/2) := by
  intro k l m hh
  obtain ⟨x,y,t,hx,hy,hs,hp,hd⟩ := h _ _ _ hh
  have he := h.parity hx
  have hf := h.parity hy
  rw [ha,Int.zero_mul] at he hf
  have hg : a*((y:Int)-x) = 2*((a/2)*((y:Int)-x)) := by
    rw [← Int.mul_assoc,show 2*(a/2) = a by omega]
  exact ⟨x,y,t,hx,hy,hs,by dsimp;omega,by dsimp;omega⟩

theorem Law.force {F : Statistic} {a : Int} (h : Law H F a) (ha : a ≠ 0)
    (hh : H k l m) : (k+l)%2 = 0 := by
  by_cases hd : a%2 = 0
  · exact force (h.half hd) (by omega) hh
  obtain ⟨x,y,t,hx,hy,hs,hp,_⟩ := h _ _ _ hh
  have he := h.parity hx
  have hf := h.parity hy
  have hg := h.parity hh
  rw [show a%2=1 by omega,Int.one_mul] at he hf hg
  omega
termination_by a.natAbs
decreasing_by omega

theorem Steps.even (h : Steps H u v) (hne : u ≠ v) (he : u%2 = v%2)
    (hh : H k l m) : m%2 = 0 := by
  obtain ⟨x,y,t,_,_,_,ht⟩ := h _ _ _ hh
  have hs := h.law.force (by omega) hh
  have hp : (u*k+v*l)%2 = 0 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod v,he,← Nat.add_mod,← Nat.mul_add]
    have : k%2 + l%2 = 0 ∨ k%2 + l%2 = 2 := by omega
    rcases this with h'|h' <;> rw [h'] <;> simp
  omega

end ClockSpectra.EqualSplit

