import ClockSpectra.EqualAffineCodes

/-! When the directed gaps coincide, the affine approximation is exact
at all levels. A reflection can be shifted to the bitwise complement. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

variable {P : Rules}

theorem Layout.only_copy (h : Layout P) {u : W} (hu : Realizes P (u.flatMap P) zero)
    (ht : arity u = 0) : u = [] := by
  obtain ⟨k,hk⟩ := copiers h.copy u ht u.length zero
  rw [Singleton.identity_op hu,id_eq] at hk
  have hd : (2:Int)^u.length ∣ (u.length:Int) := ⟨-k,by rw [Int.mul_neg];omega⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self)
  exact List.length_eq_zero_iff.mp (by omega)

theorem Layout.no_power (h : Layout P) (hz : err P = 0)
    (hne : delta P ≠ 0) (hr : D P + delta P ≠ 0) : HasClass P .I := by
  apply Singleton.no_class
  intro hn
  obtain ⟨u,hu,hv⟩ := hn.some_id
  have he := h.exact_row (g := delta P) (d := D P) rfl hz
  have hs := product_slope h.copy (affine_slope (he false)) (affine_slope (he true)) u
  have eq := hs.sign (Singleton.token_op hv) 0
  simp only [zero,Bool.false_eq_true,ite_false] at eq
  have ht : arity u ≠ 0 := fun ht => hu (h.only_copy hv ht)
  have hh := congrArg Int.natAbs eq
  rw [Int.natAbs_pow,Int.natAbs_pow] at hh
  have := (Nat.pow_left_inj ht).mp hh
  omega

theorem complement {p q : Mask} (he : ∀ n, ∃ k : Int,
    code false p n = -code false q n - 1 + 2^n*k) (j : Nat) : p j = !q j := by
  have root (p q : Mask) (hh : ∀ n, ∃ k : Int,
      code false p n = -code false q n - 1 + 2^n*k) : p 0 = !q 0 := by
    obtain ⟨k,hk⟩ := hh 1
    cases ep : p 0 <;> cases eq : q 0 <;> simp [code,ep,eq] at hk ⊢ <;> omega
  induction j generalizing p q with
  | zero => exact root p q he
  | succ j ih =>
    apply ih (p := shift p) (q := shift q)
    intro n
    obtain ⟨k,hk⟩ := he (n+1)
    rw [code,code,Bool.false_xor,Bool.false_xor,Int.pow_succ,root p q he] at hk
    refine ⟨k,?_⟩
    cases eq : q 0 <;> simp [eq] at hk <;> grind

theorem Layout.reflect_token (h : Layout P) (b : Int) (ha : ∀ n, Affine (act P 1) (-1) 1 b n) :
    ∃ j, TokenLength P Binary.ones j := by
  let l := (b+1).toNat
  let u := (-(b+1)).toNat
  have he : b - (l:Int) + u = -1 := by unfold l u;omega
  let w := pieces 1 l u
  obtain ⟨M,hM⟩ := h.bounded w
  refine ⟨_,w,rfl,stream_iff.mpr ⟨⟨M,fun _ _ => hM _⟩,?_⟩⟩
  have eq (p : Mask) (j : Nat) : op P true (w.flatMap P) p j = !p j := by
    apply complement _ j
    intro n
    obtain ⟨x,hx⟩ := h.increment l n p
    obtain ⟨y,hy⟩ := ha n (inc P l p)
    obtain ⟨z,hz⟩ := h.increment u n (act P 1 (inc P l p))
    refine ⟨-x+y+z,?_⟩
    rw [pieces_op]
    grind
  intro p
  funext j
  have hj := eq (norm true p) j
  simp only [op,norm_norm] at hj
  simpa [norm,add,Binary.ones] using hj

theorem Layout.reflection (h : Layout P) (hz : err P = 0) (hr : D P + delta P = 0) :
    HasClass P .IV := by
  have he := h.exact_row (g := -1) (d := 1) (by omega) hz
  have ho : ∃ j, TokenLength P Binary.ones j := h.reflect_token _ (he false)
  obtain ⟨j,hj⟩ := ho
  have hd : spectrum P (prepend false Binary.ones) :=
    (spectrum_iff_length ..).mpr ⟨2*j,(interleaving ..).mpr ⟨j,rfl,hj,hj⟩⟩
  have hs : spectrum P Binary.ones := spectrum_shift hd
  intro m
  constructor
  · intro hm
    obtain ⟨n,u,_,hu⟩ := (suffix_member_iff P _).mp ⟨_,hm,rfl⟩
    have hp := product_slope h.copy (affine_slope (he false)) (affine_slope (he true)) u
    have eq := hp.sign (Singleton.token_op hu)
    intro i
    change shift m (i+1) = shift m i
    have hr' := (eq i).symm.trans (eq (i+1))
    rw [Int.one_pow] at hr'
    cases e₀ : shift m i <;> cases e₁ : shift m (i+1) <;> simp [e₀,e₁] at hr' ⊢
  · intro hm
    have eq (i : Nat) : m (i+1) = m 1 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (hm i).trans ih
    cases h₀ : m 0 <;> cases h₁ : m 1
    · rw [show m = zero by funext i; cases i; exact h₀; exact (eq _).trans h₁]
      exact spectrum_zero P
    · rw [show m = prepend false Binary.ones by funext i; cases i; exact h₀; exact (eq _).trans h₁]
      exact hd
    · rw [show m = pulse by funext i; cases i; exact h₀; exact (eq _).trans h₁]
      exact spectrum_pulse hs (by intro hz'; exact Bool.false_ne_true (congrFun hz' 0).symm)
    · rw [show m = Binary.ones by funext i; cases i; exact h₀; exact (eq _).trans h₁]
      exact hs

end ClockSpectra.EqualAffine
