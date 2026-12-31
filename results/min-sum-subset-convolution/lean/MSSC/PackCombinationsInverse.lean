import MSSC.PackCombinationsRank

/-! Both inverse identities include the empty mask and zero width. -/
namespace MSSC.Edition2.Combinations
open Covering.Quota

theorem extend {d a i x : Nat} (hx : x < 2^d) (hw : ones d x = a)
    (hr : rank d a x = i) :
    x + 2^d < 2^(d+1) ∧ ones (d+1) (x+2^d) = a+1 ∧
      rank (d+1) (a+1) (x+2^d) = i+ways d (a+1) := by
  have last : (x+2^d)/2^d%2 = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx]
  have low : (x+2^d)%2^d = x := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hx]
  have w : ones (d+1) (x+2^d) = a+1 := by
    change ones d (x+2^d) + (x+2^d)/2^d%2 = _
    rw [last,← ones_mod _ (Nat.le_refl _),low,hw]
  refine ⟨by rw [Nat.pow_succ]; omega,w,?_⟩
  change rank d a (x+2^d) + _ * ways d (ones (d+1) (x+2^d)) = _
  rw [last,w,Nat.one_mul,← rank_mod,low,hr]

theorem unrank_spec {d a i : Nat} (hi : i < ways d a) :
    unrank d a i < 2^d ∧ ones d (unrank d a i) = a ∧ rank d a (unrank d a i) = i := by
  induction d generalizing a i with
  | zero =>
    have h := (ways_pos 0 a).mp (by omega)
    have := ways_le 0 a
    have e : a = 0 := by omega
    have z : i = 0 := by omega
    subst a i
    exact ⟨Nat.zero_lt_one,rfl,rfl⟩
  | succ d ih =>
    rw [unrank]
    split
    · rename_i h
      obtain ⟨hx,hw,hr⟩ := ih h
      refine ⟨by rw [Nat.pow_succ]; omega,?_,?_⟩
      · change ones d _ + (unrank d a i)/2^d%2 = _
        rw [hw,Nat.div_eq_of_lt hx]
        simp
      · change rank d a _ + _ * _ = _
        rw [hr,Nat.div_eq_of_lt hx]
        simp
    · rename_i h
      cases a with
      | zero => simp only [ways_nil] at hi h; omega
      | succ a =>
        rw [ways_succ] at hi
        have lo : i-ways d (a+1) < ways d a := by omega
        obtain ⟨hx,hw,hr⟩ := ih lo
        have s := extend hx hw hr
        rw [Nat.sub_add_cancel (Nat.le_of_not_gt h)] at s
        exact s

theorem unrank_lt {d a i : Nat} (hi : i < ways d a) : unrank d a i < 2^d :=
  (unrank_spec hi).1

theorem unrank_ones {d a i : Nat} (hi : i < ways d a) : ones d (unrank d a i) = a :=
  (unrank_spec hi).2.1

theorem rank_unrank {d a i : Nat} (hi : i < ways d a) : rank d a (unrank d a i) = i :=
  (unrank_spec hi).2.2

theorem unrank_rank {x d a : Nat} (hx : x < 2^d) (hw : ones d x = a) :
    unrank d a (rank d a x) = x := by
  induction d generalizing x a with
  | zero =>
    rw [unrank]
    omega
  | succ d ih =>
    rcases split d x hx with ⟨h,z⟩|⟨_,o,eq⟩
    · have wt : ones d x = a := by
        change ones d x + x/2^d%2 = a at hw
        rwa [z,Nat.add_zero] at hw
      have hr : rank (d+1) a x = rank d a x := by
        change rank d a x + _ * _ = _
        rw [z,Nat.zero_mul,Nat.add_zero]
      rw [hr,unrank,ite_eq_left (rank_lt h wt),ih h wt]
    · have lt := Nat.mod_lt x (Nat.two_pow_pos d)
      let y := x%2^d
      have h := extend (i:=rank d (ones d y) y) lt rfl rfl
      rw [← eq] at h
      have e := hw.symm.trans h.2.1
      rw [e,h.2.2,unrank,ite_eq_right (by omega),Nat.add_sub_cancel]
      have recov := ih lt (rfl : ones d y = ones d y)
      rw [Nat.add_sub_cancel,recov]
      exact eq.symm

end MSSC.Edition2.Combinations
