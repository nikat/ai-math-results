import ClockSpectra.GeneralReflectMinimum

/-! Decision and cost bounds for arbitrary one-copy-per-stripe profiles. -/
namespace ClockSpectra.Opposite
variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {l u : Bool → Nat}

def classOf (r : Bool) (l u : Bool → Nat) : Label :=
  if l true + u false + r.toNat = l false + u true + 1 then .IV else .II

theorem Profile.token_iff (h : Profile P X Y E s l u) (m : Mask) :
    (∃ n, TokenLength P m n) ↔ m = zero ∨
      (m = ones ∧ condition (parity (P X)) l u) := by
  constructor
  · exact fun ⟨_,ht⟩ => h.token_cases ht
  · rintro (rfl|⟨rfl,hc⟩)
    · exact ⟨_,identity_length_zero P⟩
    · exact ⟨_,h.exact_ones hc⟩

theorem Profile.short_tokens (h : Profile P X Y E s l u) {m : Mask} {n : Nat}
    (ht : TokenLength P m n) :
    ∃ k, k ≤ (P X).length-2 ∧ TokenLength P m k := by
  rcases h.token_cases ht with rfl|⟨rfl,hc⟩
  · exact ⟨0,by omega,identity_length_zero P⟩
  · exact ⟨_,by have := h.strict_size hc; have := cost_le l u; omega,h.exact_ones hc⟩

theorem Profile.program_minimum (h : Profile P X Y E s l u)
    (hc : condition (parity (P X)) l u) (a : Bool) :
    Minimum (ProgramLength P (prepend a ones)) (2*cost l u + a.toNat) :=
  (minimum_with_eraser h.erase ..).mpr ⟨_, rfl,h.minimum_ones hc⟩

private theorem via_eraser (he : P E = []) (m : Mask) :
    spectrum P m ↔ ∃ n, TokenLength P (shift m) n := by
  constructor
  · exact fun hm => (suffix_member_iff ..).mp ⟨m,hm,rfl⟩
  · rintro ⟨n,ht⟩
    have reg : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
    have hw := (length_with_eraser he (m 0) (shift m) (2*n+(m 0).toNat)).mpr ⟨n,rfl,ht⟩
    rw [reg] at hw
    exact (spectrum_iff_length ..).mpr ⟨_,hw⟩

theorem Profile.exact_class (h : Profile P X Y E s l u) :
    HasClass P (classOf (parity (P X)) l u) := by
  intro m
  rw [via_eraser h.erase,h.token_iff]
  unfold classOf condition
  split
  next h₀ =>
    simp only [h₀,and_true,space]
    constructor
    · rintro (he|he) n
      · exact (congrFun he (n+1)).trans (congrFun he n).symm
      · exact (congrFun he (n+1)).trans (congrFun he n).symm
    · intro hm
      have eq (n : Nat) : m (n+1) = m 1 := by
        induction n with
        | zero => rfl
        | succ j ih => exact (hm j).trans ih
      cases h1 : m 1
      · exact .inl (funext fun n => (eq n).trans h1)
      · exact .inr (funext fun n => (eq n).trans h1)
  next h₀ =>
    simp only [h₀,and_false,or_false,space]
    exact ⟨fun he n => congrFun he n,fun hm => funext hm⟩

theorem Profile.cost_upper (h : Profile P X Y E s l u) {m : Mask}
    {L : Nat} (hl : 3 ≤ L) (hx : (P X).length ≤ L) (hm : spectrum P m) :
    ∃ k, k ≤ 2*L-3 ∧ ProgramLength P m k := by
  obtain ⟨_,ht⟩ := (via_eraser h.erase m).mp hm
  obtain ⟨j,hj,hj'⟩ := h.short_tokens ht
  have reg : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
  have hw := (length_with_eraser h.erase (m 0) (shift m) (2*j+(m 0).toNat)).mpr ⟨j,rfl,hj'⟩
  rw [reg] at hw
  exact ⟨_,by cases m 0 <;> simp <;> omega,hw⟩

end ClockSpectra.Opposite
