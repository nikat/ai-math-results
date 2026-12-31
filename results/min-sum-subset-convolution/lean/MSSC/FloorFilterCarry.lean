import MSSC.FloorFilterPack

/-! No carries occur across coordinates. The four allowed differences
are exact, including the signed wrap by minus one. -/

namespace MSSC.FloorFilter.Packed
open MSSC.Filter MSSC.Select

theorem eight (l : Nat) : 8 ≤ radix l := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)

theorem choice_bounds {p i : Nat} (hp : 8 ≤ p) :
    0 < choiceAt p i ∧ choiceAt p i < 4*p := by
  unfold choiceAt
  split <;> omega

theorem choice_strict {p i j : Nat} (hp : 8 ≤ p) (h : i < j) (hj : j < 4) :
    choiceAt p i < choiceAt p j := by
  unfold choiceAt
  split <;> split <;> omega

private theorem multiple {p d : Int} (hp : 0 < p) (lo : -p < d) (hi : d < 2*p) :
    d % p = 0 ↔ d = 0 ∨ d = p := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h
    have a : 0 ≤ k := by
      by_cases t : 0 ≤ k
      · exact t
      have b := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ p by omega)
      rw [Int.mul_neg_one] at b
      omega
    have b : k < 2 := by
      by_cases t : k < 2
      · exact t
      have u := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (show 0 ≤ p by omega)
      omega
    rcases (show k=0 ∨ k=1 by omega) with e|e <;> simp [hk,e]
  · rintro (rfl|rfl) <;> simp

private theorem residues {p d : Int} (hp : 0 < p) (lo : -p < d) (hi : d+1 < 2*p) :
    (d % p = 0 ∨ d % p = (-1:Int) % p) ↔ d = -1 ∨ d = 0 ∨ d = p-1 ∨ d = p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, multiple hp lo (by omega),
    multiple hp (show -p < d - -1 by omega) (by omega)]
  omega

def difference (c : Lane) (x y z : Int) :=
  value c x + value c y + radix c.1 - value c z

theorem difference_bounds {c : Lane} (h : 0 < c.2.1) (x y z : Int) :
    0 < difference c x y z ∧ difference c x y z < base c := by
  unfold difference base
  have a := (value_range h x).2
  have b := (value_range h y).2
  have d := (value_range h z).2
  omega

theorem pass_iff {c : Lane} (h : 0 < c.2.1) (x y z : Int) :
    Pass (radix c.1) c.2.1 c.2.2 x y z ↔
    ∃ i : Nat, i < 4 ∧ difference c x y z = choiceAt (radix c.1) i := by
  obtain ⟨e,a⟩ := value_range h x
  obtain ⟨f,b⟩ := value_range h y
  obtain ⟨g,d⟩ := value_range h z
  have u := eight c.1
  rw [Pass,← e,← f,← g,residues (by omega) (by omega) (by omega)]
  unfold difference choiceAt
  constructor
  · rintro (r|r|r|r)
    · exact ⟨0,by decide,by simp;omega⟩
    · exact ⟨1,by decide,by simp;omega⟩
    · exact ⟨2,by decide,by simp;omega⟩
    · exact ⟨3,by decide,by simp;omega⟩
  · rintro ⟨i,t,q⟩
    split at q <;> omega

theorem word_le {cs : List Lane} (h : Good cs) (x : Int) : word cs x ≤ bias cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := lanes.mp h
    exact Nat.add_le_add (Nat.le_of_lt (value_range hc x).2)
      (Nat.mul_le_mul_left _ (ih hs))

theorem key_eq {cs : List Lane} (h : Good cs) (x y z : Int) :
    key cs x y z = encode (fun c => difference c x y z) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := lanes.mp h
    have t := word_le hs z
    have e := ih hs
    have u := (value_range hc z).2
    unfold key word bias at t e ⊢
    rw [encode,encode,encode,encode,encode,← e,Nat.mul_sub,Nat.mul_add,Nat.mul_add]
    have v := Nat.mul_le_mul_left (base c) t
    unfold difference
    omega

theorem key_lt {cs : List Lane} (h : Good cs) (x y z : Int) : key cs x y z < volume cs := by
  rw [key_eq h]
  exact encode_lt _ _ (fun c hc => (difference_bounds (h c hc) _ _ _).2)

end MSSC.FloorFilter.Packed
