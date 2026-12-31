import MSSC.ButterflyMasks

/-! The nonzero tests of a restricted product of nonnegative arrays
are existential tests on the original subset indices. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix
variable {n : Nat}

theorem sum_support (f : Mask.Addr n → Int) (ok : ∀ i, 0 ≤ f i) :
    0 ≤ Mask.addressSum n f ∧
      (0 < Mask.addressSum n f ↔ ∃ i, 0 < f i) := by
  induction n with
  | zero =>
    exact ⟨ok .nil,fun h => ⟨.nil,h⟩,by rintro ⟨⟨⟩,h⟩; exact h⟩
  | succ n ih =>
    obtain ⟨l,hit₀⟩ := ih (fun i => f (.cons false i)) (fun _ => ok _)
    obtain ⟨h,hit₁⟩ := ih (fun i => f (.cons true i)) (fun _ => ok _)
    rw [Mask.addressSum]
    refine ⟨Int.add_nonneg l h,?_,?_⟩
    · intro pos
      by_cases hl : 0 < Mask.addressSum n (fun i => f (.cons false i))
      · obtain ⟨i,hi⟩ := hit₀.mp hl
        exact ⟨.cons false i,hi⟩
      · obtain ⟨i,hi⟩ := hit₁.mp (by omega)
        exact ⟨.cons true i,hi⟩
    · rintro ⟨a,hi⟩
      cases a with
      | cons b i =>
        cases b
        · have := hit₀.mpr ⟨i,hi⟩; omega
        · have := hit₁.mpr ⟨i,hi⟩; omega

def Supported (u v : Nat) (f g : Table n) (i : Index n) : Prop :=
  ∃ a b : Mask.Addr n, Valid i (ix a) ∧ ix b = other i (ix a) ∧
    weight a = u ∧ weight b = v ∧ 0 < f (ix a) ∧ 0 < g (ix b)

theorem cut_support (u v : Nat) {f g : Table n} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (s : Mask.Addr n) :
    0 < cutSum u v (fun a => f (ix a)) (fun b => g (ix b)) s ↔
      Supported u v f g (ix s) := by
  let term (a b : Mask.Addr n) :=
    if s = union a b ∧ disjoint a b ∧ weight a = u ∧ weight b = v
      then f (ix a)*g (ix b) else 0
  have nn (a b : Mask.Addr n) : 0 ≤ term a b := by
    unfold term
    split
    · exact Int.mul_nonneg (hf _) (hg _)
    · exact Int.le_refl _
  have aux (a : Mask.Addr n) := sum_support (term a) (nn a)
  rw [cutSum,(sum_support (fun a => Mask.addressSum n (term a)) (fun a => (aux a).1)).2]
  simp only [fun a => (aux a).2]
  constructor
  · rintro ⟨a,b,hit⟩
    unfold term at hit
    split at hit
    · next h =>
      obtain ⟨valid,comp⟩ := (mask_cut a b s).mp ⟨h.1,h.2.1⟩
      refine ⟨a,b,valid,comp,h.2.2.1,h.2.2.2,?_,?_⟩
      · have := hf (ix a)
        apply Classical.byContradiction
        intro bad
        rw [show f (ix a) = 0 by omega,Int.zero_mul] at hit
        omega
      · have := hg (ix b)
        apply Classical.byContradiction
        intro bad
        rw [show g (ix b) = 0 by omega,Int.mul_zero] at hit
        omega
    · omega
  · rintro ⟨a,b,valid,comp,u',v',lo,hi⟩
    obtain ⟨eq,dis⟩ := (mask_cut a b s).mpr ⟨valid,comp⟩
    refine ⟨a,b,?_⟩
    unfold term
    rw [ite_eq_left (by exact ⟨eq,dis,u',v'⟩)]
    exact Int.mul_pos lo hi

end MSSC.RAM.Flow.Butterfly
