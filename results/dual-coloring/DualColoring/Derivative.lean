import DualColoring.Table

/-!
# Applying a substitution by a pair of coefficient projections

A generator update only depends on the two coefficient slices obtained by
clearing and setting its bit. The proof works also when the new image
depends on the coordinate it replaces.
-/

namespace DualColoring.Square
open Lean.Grind Lean.Grind.Semiring Convolution Substitution Projection

variable {F R S : Type} [CommSemiring F] [CommSemiring R] [CommSemiring S]
variable (ct : ∀ x : F, x + x = 0)

/-- The two polynomials independent of coordinate i. False selects the
constant term and true the coefficient of the generator. -/
def part : (t : Nat) → Nat → Bool → (tower ct t).carrier → (tower ct t).carrier
  | 0, _, b, x => if b then 0 else x
  | t+1, 0, b, x =>
    let u : Dual (tower ct t).carrier := x
    lift (if b then u.hi else u.lo)
  | t+1, i+1, b, x =>
    let u : Dual (tower ct t).carrier := x
    (⟨part t i b u.lo, part t i b u.hi⟩ : Dual (tower ct t).carrier)

theorem gen_head (M : Model F R) : gen (grow M) 0 = eps R := rfl

theorem gen_tail (M : Model F R) (i : Nat) :
    gen (grow M) (i+1) = lift (gen M i) := by
  change (M.e.map lift)[i]?.getD 0 = lift (M.e[i]?.getD 0)
  rw [List.getElem?_map]
  cases M.e[i]? <;> rfl

private def down (f : Hom (Dual R) S) : Hom R S where
  run x := f.run (lift x)
  zero := f.zero
  one := f.one
  add x y := by rw [lift_add, f.add]
  mul x y := by rw [lift_mul, f.mul]

private theorem down_eq {M : Model F R} (A : Free M) (f g : Hom (Dual R) S)
    (sc : ∀ c, f.run ((grow M).emb c) = g.run ((grow M).emb c))
    (eq : ∀ j, j ≠ 0 → f.run (gen (grow M) j) = g.run (gen (grow M) j)) :
    ∀ z, f.run (lift z) = g.run (lift z) := by
  refine A.presentation.generate (fun z => f.run (lift z) = g.run (lift z)) ?_ ?_ ?_ ?_
  · rintro _ ⟨c,rfl⟩
    exact sc c
  · intro j
    simpa only [gen_tail] using! eq (j+1) (by omega)
  · intro x y hx hy
    rw [lift_add, f.add, g.add, hx, hy]
  · intro x y hx hy
    rw [lift_mul, f.mul, g.mul, hx, hy]

private theorem proj_hom (t i : Nat) (f g : Hom (tower ct t).carrier S)
    (sc : ∀ c, f.run ((tower ct t).model.emb c) = g.run ((tower ct t).model.emb c))
    (eq : ∀ j, j ≠ i → f.run (gen (tower ct t).model j) = g.run (gen (tower ct t).model j))
    (x : (tower ct t).carrier) :
    f.run x = g.run (part ct t i false x) +
      f.run (gen (tower ct t).model i) * g.run (part ct t i true x) := by
  induction t generalizing i with
  | zero =>
    change f.run x = g.run x + _ * g.run 0
    rw [g.zero, mul_zero, add_zero]
    exact sc x
  | succ t ih =>
    let R := (tower ct t).carrier
    let u : Dual R := x
    let M := (tower ct t).model
    let f' : Hom (Dual R) S := f
    let g' : Hom (Dual R) S := g
    have hf : f'.run u = f'.run (lift u.lo) + f'.run (eps R) * f'.run (lift u.hi) := by
      conv => lhs; rw [decompose u]
      rw [f'.add, f'.mul]
    cases i with
    | zero =>
      have h := down_eq (tower ct t).free f' g' sc eq
      change f'.run u = g'.run (lift u.lo) + f'.run (eps R) * g'.run (lift u.hi)
      rw [hf, h, h]
    | succ i =>
      change ∀ j, j ≠ i+1 → f'.run (gen (grow M) j) = g'.run (gen (grow M) j) at eq
      have tail := ih i (down f') (down g') sc (by
        intro j hj
        simpa only [gen_tail] using! eq (j+1) (by omega))
      have head : f'.run (eps R) = g'.run (eps R) := eq 0 (by omega)
      let v : Bool → Dual R := fun b => ⟨part ct t i b u.lo, part ct t i b u.hi⟩
      have hg (b) : g'.run (v b) = (down g').run (part ct t i b u.lo) +
          g'.run (eps R) * (down g').run (part ct t i b u.hi) := by
        conv => lhs; rw [decompose (v b)]
        rw [g'.add, g'.mul]
        rfl
      change f'.run u = g'.run (v false) + f'.run (gen (grow M) (i+1)) * g'.run (v true)
      rw [hf, head, hg, hg, gen_tail]
      change (down f').run u.lo + _ * (down f').run u.hi = _ +
        (down f').run (gen (tower ct t).model i) * _
      rw [tail u.lo, tail u.hi]
      grind

theorem single_update (t i : Nat) {f : (tower ct t).carrier → (tower ct t).carrier}
    (hf : IsEndo (scalars (tower ct t).model) f)
    (miss : ∀ j, j ≠ i → f (gen (tower ct t).model j) = gen (tower ct t).model j)
    (x : (tower ct t).carrier) :
    f x = part ct t i false x + f (gen (tower ct t).model i) * part ct t i true x :=
  proj_hom ct t i ⟨f,hf.zero,hf.one,hf.add,hf.mul⟩
    ⟨id,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    (fun c => hf.fixed _ ⟨c,rfl⟩) miss x

theorem coeff_zero (t : Nat) (s : Mask) : coeff ct t 0 s = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [coeff]
    split <;> exact ih

theorem coeff_scalar (t : Nat) (c : F) (s : Mask) (hs : s ∈ masks (layout t)) :
    coeff ct t ((tower ct t).model.emb c) s = if s = [] then c else 0 := by
  induction t generalizing s with
  | zero =>
    have eq : s = [] := by simpa [layout,masks] using hs
    subst s
    rfl
  | succ t ih =>
    change coeff ct (t+1) (lift ((tower ct t).model.emb c)) s = _
    rw [layout_succ, masks, List.mem_append] at hs
    rcases hs with h | h
    · rw [coeff_low ct t _ (bit_absent h), lo_lift, ih _ h]
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
      rw [coeff_high ct t, hi_lift, coeff_zero, if_neg (by simp)]

theorem coeff_one (t : Nat) (s : Mask) (hs : s ∈ masks (layout t)) :
    coeff ct t 1 s = if s = [] then 1 else 0 := by
  rw [← (tower ct t).model.one, coeff_scalar _ _ _ _ hs]

theorem coeff_ext_mask (t : Nat) (x : (tower ct t).carrier) (s u : Mask)
    (h : ∀ j < t, j ∈ s ↔ j ∈ u) : coeff ct t x s = coeff ct t x u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [coeff, h t (by omega)]
    split <;> apply ih <;> exact fun _ hj => h _ (by omega)

/-- Canonicalize insertion of a bit to the same order as the dense table. -/
def setBit (t j : Nat) (s : Mask) : Mask :=
  (layout t).filter (fun k => decide (k = j ∨ k ∈ s))

theorem mem_setBit (t j : Nat) (s : Mask) : setBit t j s ∈ masks (layout t) :=
  mem_masks.mpr List.filter_sublist

theorem coeff_setBit (t : Nat) (x : (tower ct t).carrier) (s : Mask) (j : Nat) :
    coeff ct t x (setBit t j s) = coeff ct t x (j :: s) := by
  apply coeff_ext_mask
  intro k hk
  simp [setBit, layout, hk]

private theorem coeff_part_cons (t i : Nat) (b : Bool) (x : (tower ct t).carrier) (s : Mask)
    (hi : i < t) :
    coeff ct t (part ct t i b x) s =
      if t-1-i ∈ s then 0 else coeff ct t x (if b then (t-1-i) :: s else s) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    cases i with
    | zero =>
      change coeff ct (t+1) (lift (if b then u.hi else u.lo)) s = _
      simp only [Nat.add_sub_cancel, Nat.sub_zero, coeff, hi_lift, lo_lift, coeff_zero]
      cases b <;> by_cases h : t ∈ s <;> simp [h, coeff_old ct t _ s t (Nat.le_refl _), u]
    | succ i =>
      have ht : i < t := by omega
      have ne : t ≠ t-1-i := by omega
      have e : t+1-1-(i+1) = t-1-i := by omega
      change coeff ct (t+1) (⟨part ct t i b u.lo, part ct t i b u.hi⟩ : Dual (tower ct t).carrier) s =
        if _ then _ else coeff ct (t+1) u _
      rw [e]
      by_cases h : t ∈ s <;> cases b <;>
        simp only [coeff, h, List.mem_cons, ne, false_or, Bool.false_eq_true,
          ↓reduceIte, ih i _ ht]

theorem coeff_part (t i : Nat) (b : Bool) (x : (tower ct t).carrier) (s : Mask) (hi : i < t) :
    coeff ct t (part ct t i b x) s =
      if t-1-i ∈ s then 0 else coeff ct t x (if b then setBit t (t-1-i) s else s) := by
  cases b <;> simp only [coeff_part_cons ct t i _ x s hi, Bool.false_eq_true, ↓reduceIte, coeff_setBit]

theorem gen_coeff_mul (t i : Nat) (x : (tower ct t).carrier) (s : Mask)
    (hi : i < t) (hs : s ∈ masks (layout t)) :
    coeff ct t (gen (tower ct t).model i * x) s =
      if t-1-i ∈ s then coeff ct t x (s.erase (t-1-i)) else 0 := by
  induction t generalizing i s with
  | zero => omega
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    let M := (tower ct t).model
    change coeff ct (t+1) (gen (grow M) i * u) s =
      if t+1-1-i ∈ s then coeff ct (t+1) u (s.erase (t+1-1-i)) else 0
    rw [layout_succ, masks, List.mem_append] at hs
    cases i with
    | zero =>
      rw [gen_head, Nat.add_sub_cancel, Nat.sub_zero]
      rcases hs with h | h
      · rw [coeff_low ct t _ (bit_absent h), lo_mul, lo_eps, zero_mul,
          coeff_zero, if_neg (bit_absent h)]
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        rw [coeff_high ct t, hi_mul, lo_eps, hi_eps, zero_mul, one_mul,
          add_comm, add_zero, if_pos List.mem_cons_self, List.erase_cons_head,
          coeff_low ct t _ (bit_absent hr)]
    | succ i =>
      have ht : i < t := by omega
      have ne : t ≠ t-1-i := by omega
      have e : t+1-1-(i+1) = t-1-i := by omega
      rw [e, gen_tail]
      rcases hs with h | h
      · have ht' : t ∉ s.erase (t-1-i) := fun he => bit_absent h (List.mem_of_mem_erase he)
        rw [coeff_low ct t _ (bit_absent h), lo_mul, lo_lift, coeff_low ct t _ ht']
        exact ih i _ _ ht h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        simp only [coeff_high ct t, hi_mul, lo_lift, hi_lift, zero_mul, add_zero,
          List.mem_cons, Ne.symm ne, false_or, List.erase_cons_tail (b := t) (a := t-1-i) (by simp [ne])]
        exact ih i _ _ ht hr

theorem coeff_gen (t i : Nat) (s : Mask) (hi : i < t) (hs : s ∈ masks (layout t)) :
    coeff ct t (gen (tower ct t).model i) s = if s = [t-1-i] then 1 else 0 := by
  have he : s.erase (t-1-i) ∈ masks (layout t) :=
    mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs))
  rw [← mul_one (gen (tower ct t).model i), gen_coeff_mul ct t i 1 s hi hs,
    coeff_one ct t _ he]
  by_cases h : t-1-i ∈ s
  · have hn : s ≠ [] := by intro e; simp [e] at h
    simp [h, List.erase_eq_nil_iff, hn]
  · have hn : s ≠ [t-1-i] := by intro e; simp [e] at h
    simp [h, hn]

theorem single_replace (t i : Nat) (b x : (tower ct t).carrier) :
    (tower ct t).free.presentation.replace i b x =
      part ct t i false x + (gen (tower ct t).model i * b) * part ct t i true x := by
  let P := (tower ct t).free.presentation
  have eq := single_update ct t i (P.endo i b) (P.miss i b) x
  change P.replace i b x = part ct t i false x +
    P.replace i b (P.x i) * part ct t i true x at eq
  rw [P.hit] at eq
  exact eq

theorem single_erase (t i : Nat) (x : (tower ct t).carrier) :
    (tower ct t).free.presentation.erase i x = part ct t i false x := by
  rw [Presentation.erase, single_replace, mul_zero, zero_mul, add_zero]

theorem single_stage (t i : Nat) (b x : (tower ct t).carrier) :
    (tower ct t).free.presentation.stage i b x =
      part ct t i false x + (gen (tower ct t).model i * b) * part ct t i true x := by
  let P := (tower ct t).free.presentation
  have eq := single_update ct t i (P.stage_end i b) (P.stage_miss i b) x
  change P.stage i b x = part ct t i false x + P.stage i b (P.x i) * part ct t i true x at eq
  rw [P.stage_hit] at eq
  exact eq

end DualColoring.Square
