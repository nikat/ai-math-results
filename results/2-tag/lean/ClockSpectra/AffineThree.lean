import ClockSpectra.AffineThreeCodes

/-! Classification of the two short split pairs. Every productive
factor has the same rational slope in a given table. Prefix arithmetic
therefore constrains every XOR mask of an entire product. -/
namespace ClockSpectra.AffineThree
open Same Opposite
abbrev Word := List (Fin 3)

theorem product_slope {P : Profile.Rules} {a d : Int} (hc : P 0 = [0])
    (ha : slope false (act P 1) a d) (hb : slope false (act P 2) a d) (u : Word) :
    slope false (op P true (u.flatMap P)) (a^(u.count 1 + u.count 2))
      (d^(u.count 1 + u.count 2)) := by
  induction u with
  | nil =>
    rw [List.flatMap_nil,op_nil,List.count_nil,List.count_nil]
    rw [Nat.zero_add,Int.pow_zero,Int.pow_zero]; exact slope.id false
  | cons i u ih =>
    rw [List.flatMap_cons,op_append]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
    · have hs := (affine_slope (copier hc)).comp ih
      rw [Int.one_mul,Int.one_mul] at hs
      simp; exact hs
    · have he : (1::u).count 1 + (1::u).count 2 = (u.count 1 + u.count 2)+1 := by
        simp;omega
      rw [he,Int.pow_succ,Int.pow_succ,Int.mul_comm _ a,Int.mul_comm _ d]
      exact ha.comp ih
    · have he : (2::u).count 1 + (2::u).count 2 = (u.count 1 + u.count 2)+1 := by
        simp;omega
      rw [he,Int.pow_succ,Int.pow_succ,Int.mul_comm _ a,Int.mul_comm _ d]
      exact hb.comp ih

theorem reflective_upper {m : Mask} (hm : spectrum R m) : space .IV m := by
  obtain ⟨n,u,_,hu⟩ := (suffix_member_iff R _).mp ⟨_,hm,rfl⟩
  have hs := product_slope (P := R) rfl
    (affine_slope (fun n => (reflecting_codes n).1))
    (affine_slope (fun n => (reflecting_codes n).2)) u
  have eq := hs.sign (Singleton.token_op hu)
  intro j
  have h₀ := eq j
  have h₁ := eq (j+1)
  change shift m (j+1) = shift m j
  have he := h₀.symm.trans h₁
  rw [Int.one_pow] at he
  cases e₀ : shift m j <;> cases e₁ : shift m (j+1) <;> simp [e₀,e₁] at he ⊢

theorem reflective_witness : Realizes R (R 1) Binary.ones := by
  have eq (xs : List Bool) : run R (R 1) xs = R 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> exact ih
  exact ⟨⟨3,fun xs => by rw [eq]; exact Nat.le_refl 3⟩,fun xs => by rw [eq]; rfl⟩

theorem reflecting_class : HasClass (Pump.table reflecting) .IV := by
  have ho : spectrum R Binary.ones := ⟨_,reflective_witness⟩
  have hd : spectrum R (prepend false Binary.ones) := by
    refine ⟨[1,1],realizes_iff.mpr ⟨rfl,fun x => ?_⟩⟩
    cases x <;> exact reflective_witness
  intro m
  refine ⟨reflective_upper,fun hm => ?_⟩
  have eq (j : Nat) : m (j+1) = m 1 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hm j).trans ih
  cases h₀ : m 0 <;> cases h₁ : m 1
  · rw [show m = zero by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact spectrum_zero R
  · rw [show m = prepend false Binary.ones by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact hd
  · rw [show m = pulse by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact spectrum_pulse ho (by intro he; exact Bool.false_ne_true (congrFun he 0).symm)
  · rw [show m = Binary.ones by funext i; cases i; exact h₀; exact (eq _).trans h₁]
    exact ho

theorem copiers {P : Profile.Rules} (hc : P 0 = [0]) (u : Word)
    (he : u.count 1 + u.count 2 = 0) (n : Nat) :
    Affine (op P true (u.flatMap P)) 1 1 u.length n := by
  induction u with
  | nil => exact fun p => ⟨0,by simp⟩
  | cons i u ih =>
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
    · simp at he
      intro p
      obtain ⟨j,hj⟩ := copier hc n p
      obtain ⟨k,hk⟩ := ih (by omega) (act P 0 p)
      rw [List.flatMap_cons,op_append,List.length_cons]
      refine ⟨k+j,?_⟩
      change 1 * code false (op P true (u.flatMap P) (act P 0 p)) n = _
      grind
    · simp at he
    · simp at he

theorem contracting_identity {u : Word} (hu : Realizes C (u.flatMap C) zero) :
    u = [] := by
  have hs := product_slope (P := C) rfl
    (affine_slope (fun n => (contracting_codes n).1))
    (affine_slope (fun n => (contracting_codes n).2)) u
  have he := hs.sign (Singleton.token_op hu) 0
  simp [zero] at he
  have ht : u.count 1 + u.count 2 = 0 := by
    by_cases hn : u.count 1 + u.count 2 = 0
    · exact hn
    have hh := congrArg Int.natAbs he
    rw [Int.natAbs_pow] at hh
    have := (Nat.pow_left_inj hn).mp (show 3^(u.count 1 + u.count 2) =
        1^(u.count 1 + u.count 2) by simpa [eq_comm] using hh)
    contradiction
  obtain ⟨k,hk⟩ := copiers (P := C) rfl u ht u.length zero
  rw [Singleton.identity_op hu,id_eq] at hk
  have hd : (2:Int)^u.length ∣ (u.length:Int) := ⟨-k,by rw [Int.mul_neg];omega⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self)
  exact List.length_eq_zero_iff.mp (by omega)

theorem contracting_class : HasClass (Pump.table contracting) .I := by
  apply Singleton.no_class
  intro hn
  obtain ⟨u,hu,hv⟩ := hn.some_id
  exact hu (contracting_identity hv)

end ClockSpectra.AffineThree

