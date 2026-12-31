import ClockSpectra.Primitive
import ClockSpectra.BinaryBase

/-! The primitive section law on any alphabet. A bounded positive word
    forces an eraser, the full three-cycle of nonzero suffixes, and a
    sharp cost of at most two tokens per suffix. -/
namespace ClockSpectra.Primitive
variable {α : Type} {P : Table α} {t : Bool} {w : List α}

/-- Maximizing the number of zero-weight letters on the first plateau
    rules out a nonerasing table. -/
theorem eraser (g : Shape P t) (hb : Bounded P w) (hp : 0 < mass (cost P) w) :
    ∃ e, P e = [] := by
  apply Classical.byContradiction
  intro ne
  let q (i) := max 1 (cost P i)
  have le (i) : cost P i ≤ q i := Nat.le_max_right _ _
  have mono (i) : 2 * q i ≤ mass q (P i) := by
    by_cases h : cost P i = 0
    · have even : parity (P i) = false := by
        exact (by decide : ∀ a b c, fee a b c = 0 → a = false) _ _ _ h
      have hn := List.length_pos_iff.mpr (show P i ≠ [] from fun e => ne ⟨i,e⟩)
      simp only [parity,decide_eq_false_iff_not] at even
      have hlen (u : List α) : u.length ≤ mass q u := by
        induction u with
        | nil => exact Nat.le_refl 0
        | cons j v ih =>
          rw [List.length_cons,mass_cons]
          have : 1 ≤ q j := Nat.le_max_left _ _
          omega
      have := hlen (P i)
      rw [show q i = 1 from by simp [q,h]]
      omega
    · rw [show q i = cost P i from Nat.max_eq_right (by omega)]
      exact Nat.le_trans (balance g i).1 (mass_le le _)
  have bound (i) : q i ≤ 2 := Nat.max_le.mpr ⟨by decide,cost_bound _ _⟩
  obtain ⟨xs,hx,hflat⟩ := mass_peak hb (cost_bound P) (fun i => (balance g i).1)
  obtain ⟨ys,_,hy⟩ := mass_peak (bounded_run hb xs) bound mono
  let v := run P (run P w xs) ys
  let C (i) := (∃ zs, i ∈ run P v zs) ∧ 0 < cost P i
  have eq (i) (hi : C i) : 2 * cost P i = mass q (P i) := by
    obtain ⟨⟨zs,hz⟩,hi⟩ := hi
    rw [mass_eq_reachable (Or.inl mono) hy hz,show q i = cost P i from Nat.max_eq_right hi]
  have same (i) (hi : C i) : mass (cost P) (P i) = 2 * cost P i :=
    Nat.le_antisymm (Nat.le_trans (mass_le le _) (Nat.le_of_eq (eq i hi).symm)) (balance g i).1
  have keep (i) (hi : C i) (j) (hj : j ∈ P i) : C j := by
    have h := mass_eq_on_letters le ((same i hi).trans (eq i hi)) j hj
    obtain ⟨⟨zs,hz⟩,_⟩ := hi
    obtain ⟨x,hh⟩ := production_occurrence hz hj
    exact ⟨⟨zs ++ [x],by rw [run_one_more]; exact hh⟩,h.symm ▸ (Nat.le_max_left 1 _)⟩
  have pos : 0 < mass (cost P) v := by
    unfold v
    rw [hflat]
    exact Nat.lt_of_lt_of_le hp hx
  obtain ⟨i,hi,hp'⟩ := positive pos
  obtain ⟨j,hj,hz⟩ := closed_labels g keep same ⟨i,⟨⟨[],hi⟩,hp'⟩,hp'⟩ (false,false)
  exact (Nat.ne_of_gt hj.2) ((zero_iff _ _).mpr hz)

def Solves (u : Mask) : Prop := ∀ n, u (n+2) = (u n ^^ u (n+1))

theorem necessary (g : Shape P t) {m : Mask} (h : spectrum P m) : Solves (shift m) :=
  g.recurs m h

/-- A production block and its one-letter precursor have the same
    boundedness status. -/
theorem single_iff (P : Table α) (i : α) : Bounded P [i] ↔ Bounded P (P i) := by
  constructor
  · intro h; simpa [run,sweep] using bounded_run h [false]
  · rintro ⟨n,hn⟩
    refine ⟨n+1,?_⟩
    rintro (_|⟨x,xs⟩)
    · change 1 ≤ n+1; omega
    · cases x
      · simpa [run,sweep] using Nat.le_succ_of_le (hn xs)
      · simp [run,sweep]

/-- The local law reduces class I versus a pulse to boundedness alone. -/
theorem pulse_iff_bounded (g : Shape P t) : spectrum P pulse ↔ ∃ i, Bounded P (P i) := by
  constructor
  · rintro ⟨_|⟨i,w⟩,hw⟩
    · exact False.elim (Bool.false_ne_true (hw.2 []))
    · exact ⟨i,(single_iff _ _).mp (bounded_letters.mp hw.1 i (by simp))⟩
  · rintro ⟨i,hi⟩
    by_cases h : cost P i = 0
    · obtain ⟨a,b,c⟩ := (by decide : ∀ a b c, fee a b c = 0 →
          a = false ∧ b = false ∧ c = false) _ _ _ h
      apply Binary.pulse_of_zero (A := i)
      refine ⟨hi,?_⟩
      simpa using g.translation (w := [i]) (u := zero) (fun _ => rfl)
        (by simpa using b) (by simpa [zero] using a) (by simpa [zero] using c)
    · obtain ⟨e,he⟩ := eraser g ((single_iff _ _).mpr hi) (by simp [h,Nat.pos_iff_ne_zero])
      exact Binary.pulse_of_zero (A := e) (by rw [he]; exact realizes_nil P)

/-- A single bounded token can supply the suffix starting with 01. -/
def Direct01 (P : Table α) : Prop :=
  ∃ i, Bounded P (P i) ∧ shear P (P i) = false ∧
    parity (P i) = false ∧ second P (P i) = true

/-- Only the pair 01 can require a second token. -/
noncomputable def price (P : Table α) (u : Mask) : Nat := by
  classical
  exact if u 0 then 1 else if u 1 then (if Direct01 P then 1 else 2) else 0

private theorem price_le {u : Mask} {k : Nat} (hk : TokenLength P u k) : price P u ≤ k := by
  classical
  obtain ⟨v,rfl,hv⟩ := hk
  have ha : parity (v.flatMap P) = u 0 := hv.2 []
  have hc : second P (v.flatMap P) = u 1 := hv.2 [false]
  have hs := shear_translates hv.2
  cases v with
  | nil => simp [price,← ha,← hc,second,sweep]
  | cons i v =>
    cases v with
    | nil =>
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at ha hc hs hv
      by_cases h : Direct01 P
      · cases h₀ : u 0 <;> cases h₁ : u 1 <;> simp [price,h₀,h₁,h]
      have h' : u 0 = false → u 1 = true → False :=
        fun a c => h ⟨i,hv.1,hs,ha.trans a,hc.trans c⟩
      cases h₀ : u 0 <;> cases h₁ : u 1 <;> simp_all [price]
    | cons j v =>
      simp only [price,List.length_cons]
      repeat' first | split | omega

private theorem first_one (g : Shape P t) (hb : Bounded P w) (hp : 0 < mass (cost P) w)
    (c : Bool) : ∃ i, Bounded P (P i) ∧ shear P (P i) = false ∧
      parity (P i) = true ∧ second P (P i) = c := by
  obtain ⟨i,hi,he,_⟩ := saturated_labels g hb hp (true,c)
  have hv : Bounded P (P i) := by simpa [run,sweep] using bounded_run hi [false]
  exact ⟨i,hv,(by decide : ∀ a b d c : Bool, tag a b d = (true,c) →
    b = false ∧ a = true ∧ d = c) _ _ _ _ he⟩

theorem token_minimum (g : Shape P t) (hb : Bounded P w) (hp : 0 < mass (cost P) w)
    (u : Mask) (h : Solves u) : Minimum (TokenLength P u) (price P u) := by
  classical
  refine ⟨?_,fun _ hk => price_le hk⟩
  have one (i) (hi : Bounded P (P i)) (hs : shear P (P i) = false)
      (ha : parity (P i) = u 0) (hc : second P (P i) = u 1) : TokenLength P u 1 := by
    refine ⟨[i],rfl,?_⟩
    constructor
    · simpa using hi
    · apply g.translation h <;> simp [hs,ha,hc]
  cases a : u 0
  · cases c : u 1
    · rw [show price P u = 0 by simp [price,a,c]]
      exact ⟨[],rfl,(realizes_nil P).1,g.translation h rfl a.symm c.symm⟩
    · by_cases direct : Direct01 P
      · rw [show price P u = 1 by simp [price,a,c,direct]]
        obtain ⟨i,hi,hs,ha,hc⟩ := direct
        exact one i hi hs (ha.trans a.symm) (hc.trans c.symm)
      · rw [show price P u = 2 by simp [price,a,c,direct]]
        obtain ⟨i,hi,si,ai,ci⟩ := first_one g hb hp false
        obtain ⟨j,hj,sj,aj,cj⟩ := first_one g hb hp true
        refine ⟨[i,j],rfl,?_,?_⟩
        · simpa using bounded_append.mpr ⟨hi,hj⟩
        · apply g.translation h <;>
            simp [parity_append,shear_append,second_mul,si,sj,ai,aj,ci,cj,a,c]
  · rw [show price P u = 1 by simp [price,a]]
    obtain ⟨i,hi,hs,ha,hc⟩ := first_one g hb hp (u 1)
    exact one i hi hs (ha.trans a.symm) hc

theorem minimum_length (g : Shape P t) (hb : Bounded P w) (hp : 0 < mass (cost P) w)
    (a : Bool) (u : Mask) (h : Solves u) :
    Minimum (ProgramLength P (prepend a u)) (a.toNat + 2 * price P u) := by
  obtain ⟨e,he⟩ := eraser g hb hp
  rw [minimum_with_eraser he]
  exact ⟨_,Nat.add_comm _ _,token_minimum g hb hp u h⟩

theorem spectrum_iff (g : Shape P t) (hb : Bounded P w) (hp : 0 < mass (cost P) w)
    (m : Mask) : spectrum P m ↔ Solves (shift m) := by
  refine ⟨necessary g,fun h => ?_⟩
  have self : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
  have hw := (minimum_length g hb hp (m 0) _ h).1
  rw [self] at hw
  exact (spectrum_iff_length ..).mpr ⟨_,hw⟩

/-- No bound on alphabet size. The nontrivial suffix case forces an
    eraser and the prices above. This is conditional on the section law. -/
theorem trichotomy (g : Shape P t) :
    HasClass P .I ∨ HasClass P .II ∨
    ((∃ e, P e = []) ∧ (∀ m, spectrum P m ↔ Solves (shift m)) ∧
      ∀ a u, Solves u → Minimum (ProgramLength P (prepend a u)) (a.toNat + 2 * price P u)) := by
  by_cases hu : ∃ m, spectrum P m ∧ m 1 = true
  · obtain ⟨m,⟨w,hw⟩,ha⟩ := hu
    have hp := positive_of_flip (P := P) (w := w) ((hw.2 [false]).trans ha)
    exact .inr (.inr ⟨eraser g hw.1 hp,spectrum_iff g hw.1 hp,minimum_length g hw.1 hp⟩)
  by_cases h : spectrum P pulse
  · exact .inr (.inl (Binary.classII h fun m hm => Bool.eq_false_iff.mpr
      fun he => hu ⟨m,hm,he⟩))
  exact .inl (Binary.classI h)

end ClockSpectra.Primitive
