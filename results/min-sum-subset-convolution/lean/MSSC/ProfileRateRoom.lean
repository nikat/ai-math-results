import MSSC.ProfileRateGaps

/-! One address bit pays for the strict rectangular inequality in every
integer multiple of any of the seven designs. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

def Room (x y z p : ℕ) : Prop := (x*y+y*z+z*x)^2 < 4*x*y*z*p

theorem integral_room {D : Design} (h : D ∈ designs) :
    let v := recipe D
    Room v.W v.omega v.xi (v.phi - v.r - 1) := by
  simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Room] <;> decide +kernel

theorem room_scale {x y z p n : ℕ} (h : Room x y z (p-1)) (hn : 0 < n) :
    Room (n*x) (n*y) (n*z) (n*p-1) := by
  unfold Room at *
  have a : n*(p-1) ≤ n*p-1 := by rw [Nat.mul_sub,Nat.mul_one]; omega
  calc
    _ = n^4*(x*y+y*z+z*x)^2 := by ring
    _ < n^4*(4*x*y*z*(p-1)) := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hn)
    _ = 4*(n*x)*(n*y)*(n*z)*(n*(p-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a

namespace Sample

variable (s : Sample D)
def priceBits := s.phi - s.r - 1

theorem rectangle : Room s.saved s.omegaWidth s.xiWidth s.priceBits := by
  have e := room_scale (integral_room s.hd) s.hN
  rw [Nat.mul_sub] at e
  exact e

theorem rectangle_dims :
    0 < s.saved ∧ 0 < s.omegaWidth ∧ 0 < s.xiWidth ∧
    s.r+s.priceBits < s.phi ∧
    s.saved+s.omegaWidth ≤ s.priceBits ∧
    s.omegaWidth+s.xiWidth ≤ s.priceBits ∧
    s.xiWidth+s.saved ≤ s.priceBits := by
  have h := s.cond.1
  unfold Recipe.shape at h
  obtain ⟨_,_,_,_,_,a,_,b,c,_,_,_,_,_,_,_,_,u⟩ := h
  have k := Nat.mul_lt_mul_of_pos_left u s.hN
  have t := Nat.mul_le_mul_left s.N (le_max_left ((recipe D).W+(recipe D).omega)
    (max ((recipe D).omega+(recipe D).xi) ((recipe D).xi+(recipe D).W)))
  have v := Nat.mul_le_mul_left s.N (le_max_right ((recipe D).W+(recipe D).omega)
    (max ((recipe D).omega+(recipe D).xi) ((recipe D).xi+(recipe D).W)))
  have x := Nat.mul_le_mul_left s.N (le_max_left ((recipe D).omega+(recipe D).xi)
    ((recipe D).xi+(recipe D).W))
  have y := Nat.mul_le_mul_left s.N (le_max_right ((recipe D).omega+(recipe D).xi)
    ((recipe D).xi+(recipe D).W))
  simp only [Nat.mul_add] at k t x y
  refine ⟨Nat.mul_pos s.hN a,Nat.mul_pos s.hN b,Nat.mul_pos s.hN c,?_⟩
  unfold priceBits phi r saved omegaWidth xiWidth
  omega

theorem width_room :
    0 < s.r ∧ s.r < s.z1+s.z2+s.z3 ∧
    s.z1+s.z2+s.z3 + (s.x1+s.x2) < s.phi ∧
    s.h1+s.h2+s.z3 < s.L := by
  have h := s.cond.1
  unfold Recipe.shape at h
  obtain ⟨_,_,_,_,_,_,rpos,_,_,_,_,_,_,a,b,c,_,_⟩ := h
  have r₁ := Nat.mul_lt_mul_of_pos_left a s.hN
  have r₂ := Nat.mul_lt_mul_of_pos_left b s.hN
  have r₃ := Nat.mul_lt_mul_of_pos_left c s.hN
  simp only [Recipe.sumH,Recipe.sumZ,Recipe.sumX,Nat.mul_add] at r₁ r₂ r₃
  refine ⟨Nat.mul_pos s.hN rpos,r₁,r₃,?_⟩
  unfold h1 h2 Recipe.h1 Recipe.h2 z3 L
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem budget_slack : (2:ℕ)^s.r * 2^s.priceBits < 2^s.phi := by
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) s.rectangle_dims.2.2.2.1

theorem all_bounds (D : Design) (valid : D ∈ designs) (c : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ d : ℕ, ∀ s : Sample D, s.N = N →
      s.localChecks c ∧ Room s.saved s.omegaWidth s.xiWidth s.priceBits ∧ s.Sized c d := by
  obtain ⟨a,ha⟩ := local_bounds D valid c
  obtain ⟨b,hb⟩ := finite_bounds D c
  refine ⟨a+b,fun N hN => ?_⟩
  obtain ⟨d,e⟩ := hb N (by omega)
  exact ⟨d,fun s h => ⟨ha s (by omega),s.rectangle,e s h⟩⟩

end Sample

end
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.all_bounds
