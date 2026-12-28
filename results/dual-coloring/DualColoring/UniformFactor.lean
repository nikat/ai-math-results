import DualColoring.UniformProduct

/-!
# Uniform nonlinear substitution on coefficient arrays

A stage splits the input at the selected coordinate. One ranked product
updates the derivative slice. Scattering only the coefficients omitting
the selected bit implements the final multiplication by the generator.
Each pending multiplier undergoes the current stage before the recursive
call. The final stage uses the saved multiplier, so the same array is
shared by all the calls at that depth.
-/

namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution Substitution
open Lean.Grind.Semiring

def unitVec (z o t : Nat) : Work Vec :=
  tab t fun s => tick 4 (if s = [] then o else z)

theorem unit_rep (S : Supply) (t : Nat) :
    Rep S t (unitVec (enc S 0) (enc S 1) t).val 1 := by
  intro s hs
  rw [unitVec, read_tab _ _ hs, tick_val, coeff_one S.param.ct t s hs]
  split <;> rfl

theorem unit_cost (z o t : Nat) : (unitVec z o t).cost ≤ 100*(t+1)^2*2^t := by
  refine Nat.le_trans (tab_bound _ _ (c := 4) (fun _ _ => Nat.le_refl _)) ?_
  apply Nat.mul_le_mul_right
  have := Nat.one_le_pow 2 (t+1) (Nat.succ_pos _)
  omega

/-- Per cell allow a membership test, bit insertion, one read and control. -/
def derivative (z t i : Nat) (X : Vec) : Work Vec :=
  tab t fun s => tick (64*(t+1)^2)
    (if t-1-i ∈ s then z else read X (setBit t (t-1-i) s))

def scatter (t i : Nat) (X Y : Vec) : Work Vec :=
  tab t fun s => tick (64*(t+1)^2)
    (if t-1-i ∈ s then read Y (s.erase (t-1-i)) else read X s)

def stage (T : Ops) (z t i : Nat) (B X : Vec) : Work Vec := do
  let d ← derivative z t i X
  let p ← product T z t B d
  let out ← scatter t i X p
  tick 8 out

variable {S : Supply} {t i : Nat} {X B : Vec}
    {x b : (tower S.param.ct t).carrier}

theorem derivative_rep (hx : Rep S t X x) (hi : i < t) :
    Rep S t (derivative (enc S 0) t i X).val (part S.param.ct t i true x) := by
  intro s hs
  rw [derivative, read_tab _ _ hs, tick_val, coeff_part _ _ _ _ _ _ hi]
  by_cases m : t-1-i ∈ s
  · rw [if_pos m, if_pos m]
  · rw [if_neg m, if_neg m, if_pos rfl, hx _ (mem_setBit _ _ _)]

theorem stage_rep (hb : Rep S t B b) (hx : Rep S t X x) (hi : i < t) :
    Rep S t (stage (ops S) (enc S 0) t i B X).val
      ((tower S.param.ct t).free.presentation.stage i b x) := by
  have hp := product_rep hb (derivative_rep hx hi)
  intro s hs
  simp only [stage, bind_val, tick_val, scatter, read_tab _ _ hs]
  rw [single_stage, mul_assoc, coeff_add, gen_coeff_mul _ _ _ _ _ hi hs,
    coeff_part _ _ _ _ _ _ hi]
  by_cases m : t-1-i ∈ s
  · have he : s.erase (t-1-i) ∈ masks (layout t) :=
      mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs))
    rw [if_pos m, if_pos m, if_pos m, add_comm 0, add_zero, hp _ he]
  · simp only [m, Bool.false_eq_true, ↓reduceIte, add_zero, hx s hs]

theorem stage_cost (T : Ops) (z t i : Nat) (B X : Vec) :
    (stage T z t i B X).cost ≤ 1400*(t+1)^4*2^t := by
  let d := derivative z t i X
  let p := product T z t B d.val
  have a : d.cost ≤ (64*(t+1)^2 + 64*(t+1)^2)*2^t :=
    tab_bound _ _ (fun _ _ => Nat.le_refl _)
  have c : (scatter t i X p.val).cost ≤ (64*(t+1)^2 + 64*(t+1)^2)*2^t :=
    tab_bound _ _ (fun _ _ => Nat.le_refl _)
  refine Nat.le_trans (Nat.add_le_add a (Nat.add_le_add
    (product_cost_sharp T z t B d.val) (Nat.add_le_add c (Nat.le_refl 8)))) ?_
  have pos := Nat.one_le_pow t 2 (by decide)
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le pos
  rw [eq]
  grind

abbrev Pending := List (Nat × Vec)

def advance (T : Ops) (z t i : Nat) (B : Vec) (p : Nat × Vec) :
    Work (Nat × Vec) := do
  let y ← stage T z t i B p.2
  tick 4 (p.1, y)

/-- Update each remaining multiplier exactly once at this depth, then
replay the saved stage on the returned table. -/
def factor (T : Ops) (z t : Nat) (X : Vec) : Pending → Work Vec
  | [] => tick 4 X
  | (i,B) :: ps =>
    let updated := walk ps (advance T z t i B)
    let inner := factor T z t X updated.val
    let out := stage T z t i B inner.val
    ⟨out.val, updated.cost + inner.cost + out.cost + 8⟩
termination_by ps => ps.length
decreasing_by simp [walk_val]

private theorem advance_ids (T : Ops) (z t i : Nat) (B : Vec) (ps : Pending) :
    (walk ps (advance T z t i B)).val.map Prod.fst = ps.map Prod.fst := by
  rw [walk_val, List.map_map]
  rfl

theorem factor_rep (hx : Rep S t X x) (ps : Pending)
    (b : Nat → (tower S.param.ct t).carrier)
    (hb : ∀ p ∈ ps, p.1 < t ∧ Rep S t p.2 (b p.1)) :
    Rep S t (factor (ops S) (enc S 0) t X ps).val
      ((tower S.param.ct t).free.presentation.factor (ps.map Prod.fst) b x) := by
  generalize hn : ps.length = n
  induction n generalizing ps b with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero hn
    subst ps
    rw [factor, List.map_nil, Presentation.factor_nil]
    exact hx
  | succ n ih =>
    cases ps with
    | nil => simp at hn
    | cons p ps =>
      obtain ⟨i,B⟩ := p
      have head := hb (i,B) List.mem_cons_self
      have hi : i < t := head.1
      let P := (tower S.param.ct t).free.presentation
      let next := walk ps (advance (ops S) (enc S 0) t i B)
      have len : next.val.length = n := by
        simpa [next] using Nat.succ.inj hn
      have ok : ∀ p ∈ next.val, p.1 < t ∧ Rep S t p.2 ((P.stage i (b i) ∘ b) p.1) := by
        intro p hp
        simp only [next, walk_val] at hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        have tail := hb q (List.mem_cons_of_mem _ hq)
        exact ⟨tail.1, stage_rep head.2 tail.2 hi⟩
      have recResult := ih next.val _ ok len
      simp only [next, advance_ids] at recResult
      rw [factor, List.map_cons, Presentation.factor_cons, Function.comp_apply]
      exact stage_rep head.2 recResult hi

private theorem factor_aux (T : Ops) (z t : Nat) (X : Vec) (ps : Pending) :
    (factor T z t X ps).cost ≤ 4 + ps.length^2 * (1400*(t+1)^4*2^t + 16) := by
  generalize hn : ps.length = n
  induction n generalizing ps with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero hn
    subst ps
    simp [factor]
  | succ n ih =>
    cases ps with
    | nil => simp at hn
    | cons p ps =>
      obtain ⟨i,B⟩ := p
      have len : ps.length = n := Nat.succ.inj hn
      let next := walk ps (advance T z t i B)
      have ready := ih next.val (by simp only [next, walk_val, List.length_map, len])
      have cost : next.cost ≤ n * ((1400*(t+1)^4*2^t + 4) + 4) := by
        rw [← len]
        exact walk_bound ps _ (fun p _ =>
          Nat.add_le_add (stage_cost T z t i B p.2) (Nat.le_refl 4))
      rw [factor]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cost ready)
        (stage_cost T z t i B (factor T z t X next.val).val)) (Nat.le_refl 8)) ?_
      generalize 1400*(t+1)^4*2^t = c
      grind

theorem factor_cost_sharp (T : Ops) (z t : Nat) (X : Vec) (ps : Pending)
    (len : ps.length ≤ t) : (factor T z t X ps).cost ≤ 1420*(t+1)^6*2^t := by
  refine Nat.le_trans (factor_aux T z t X ps) ?_
  refine Nat.le_trans (Nat.add_le_add (Nat.le_refl 4)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2))) ?_
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le (Nat.one_le_pow t 2 (by decide))
  rw [eq]
  grind

theorem factor_cost (T : Ops) (z t : Nat) (X : Vec) (ps : Pending)
    (len : ps.length ≤ t) : (factor T z t X ps).cost ≤ 10000*(t+1)^6*2^t :=
  Nat.le_trans (factor_cost_sharp T z t X ps len)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end DualColoring.Uniform
