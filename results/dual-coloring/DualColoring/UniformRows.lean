import DualColoring.UniformSchedule

/-!
# Uniform linear changes of basis on dense arrays

Each instruction performs a single pass over the coefficients. Two shifted
copies of the derivative slice supply the contributions with the two row
weights. The row instructions are generated from the points, then applied
in reverse order to the array.
-/

namespace DualColoring.Uniform
open Lean.Grind Lean.Grind.Semiring Binary RAM RAM.Word Square Convolution

def rowSlice (z0 t i : Nat) (b : Bool) (X : Vec) (s : Mask) : Nat :=
  if t-1-i ∈ s then z0 else read X (if b then setBit t (t-1-i) s else s)

def rowTerm (T : Ops) (z0 t i j c : Nat) (X : Vec) (s : Mask) : Nat :=
  if t-1-j ∈ s then alu T true c (rowSlice z0 t i true X (s.erase (t-1-j))) else z0

/-- Three reads, four membership tests, two deletions, two bit insertions
and four scalar lookups per cell, with the loop and arithmetic overhead. -/
def rowStep (T : Ops) (z0 t : Nat) (m : Move Nat) (X : Vec) : Work Vec :=
  tab t (fun s => tick (256*(t+1)^2)
    (alu T false (rowSlice z0 t m.i false X s)
      (alu T false (rowTerm T z0 t m.i m.i m.c X s)
        (rowTerm T z0 t m.i m.j m.d X s))))

def rowLoop (T : Ops) (z0 t : Nat) (X : Vec) : List (Move Nat) → Work Vec
  | [] => tick 8 X
  | m :: ms => do
    let Y ← rowLoop T z0 t X ms
    let Z ← rowStep T z0 t m Y
    tick 8 Z

/-- Generate and execute a linear transformation on word arrays.
True selects interpolation and false selects evaluation. -/
def change (T : Ops) (z0 z1 t : Nat) (d : Bool) (us : List Nat) (X : Vec) : Work Vec := do
  let ms ← schedule T z0 z1 d 0 us []
  rowLoop T z0 t X ms

variable {S : Supply} {t i j : Nat} {X : Vec} {x : (tower S.param.ct t).carrier}

private theorem rowSlice_rep (hx : Rep S t X x) (hi : i < t) (b : Bool)
    {s : Mask} (hs : s ∈ masks (layout t)) :
    rowSlice (enc S 0) t i b X s = enc S (coeff S.param.ct t (part S.param.ct t i b x) s) := by
  rw [rowSlice, coeff_part S.param.ct t _ _ _ _ hi]
  split
  · rfl
  · apply hx
    split
    · exact mem_setBit _ _ _
    · exact hs

private theorem smul_coeff {F : Type} [CommSemiring F] (ct : ∀ a : F, a+a=0)
    (t : Nat) (c : F) (x : (tower ct t).carrier) (s : Mask) :
    coeff ct t ((tower ct t).model.emb c * x) s = c * coeff ct t x s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let u : Dual (tower ct t).carrier := x
    change coeff ct (t+1) ((⟨(tower ct t).model.emb c,0⟩ : Dual _) * u) s =
      c * coeff ct (t+1) u s
    simp only [coeff, lo_mul, hi_mul, zero_mul, add_zero]
    split <;> apply ih

private theorem rowTerm_rep (hx : Rep S t X x) (hi : i < t) (hj : j < t)
    (c : S.carrier) {s : Mask} (hs : s ∈ masks (layout t)) :
    rowTerm (ops S) (enc S 0) t i j (enc S c) X s =
      enc S (coeff S.param.ct t (gen (tower S.param.ct t).model j *
        ((tower S.param.ct t).model.emb c * part S.param.ct t i true x)) s) := by
  rw [rowTerm, gen_coeff_mul S.param.ct t j _ _ hj hs]
  split
  · have he : s.erase (t-1-j) ∈ masks (layout t) :=
      mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs))
    rw [rowSlice_rep hx hi _ he, alu_enc, smul_coeff]
    rfl
  · rfl

private theorem row_formula {F : Type} [Field F] (ct : ∀ a : F, a+a=0)
    (t : Nat) (m : Move F) (hi : m.i < t) (x : (tower ct t).carrier) :
    (Move.extend (tower ct t).free m).run x =
      part ct t m.i false x +
        (gen (tower ct t).model m.i *
            ((tower ct t).model.emb m.c * part ct t m.i true x) +
          gen (tower ct t).model m.j *
            ((tower ct t).model.emb m.d * part ct t m.i true x)) := by
  have h : m.i < (tower ct t).model.e.length := by rw [(tower ct t).rank]; exact hi
  rw [single_update ct t m.i (Move.extend (tower ct t).free m).isEndo
      (Move.extend_miss _ m), Move.extend_hit _ m h]
  grind

private theorem rowStep_rep (hx : Rep S t X x) (m : Move S.carrier)
    (hi : m.i < t) (hj : m.j < t) :
    Rep S t (rowStep (ops S) (enc S 0) t (encodeMove S m) X).val
      ((Move.extend (tower S.param.ct t).free m).run x) := by
  intro s hs
  rw [rowStep, read_tab t _ hs, tick_val, row_formula _ _ _ hi, coeff_add, coeff_add]
  simp only [encodeMove, rowSlice_rep hx hi _ hs, rowTerm_rep hx hi hi m.c hs,
    rowTerm_rep hx hi hj m.d hs, alu_enc, Bool.false_eq_true, ↓reduceIte]

private theorem rowLoop_rep (hx : Rep S t X x) (ms : List (Move S.carrier))
    (bounds : ∀ m ∈ ms, m.i < t ∧ m.j < t) :
    Rep S t (rowLoop (ops S) (enc S 0) t X (ms.map (encodeMove S))).val
      (Move.apply (tower S.param.ct t).free ms x) := by
  induction ms with
  | nil => exact hx
  | cons m ms ih =>
    obtain ⟨hi,hj⟩ := bounds m List.mem_cons_self
    exact rowStep_rep (ih (fun _ h => bounds _ (List.mem_cons_of_mem _ h))) m hi hj

theorem change_rep (d : Bool) {us : List Nat} (len : us.length = t)
    (valid : ∀ i ∈ us, i < S.values.length) (hx : Rep S t X x) :
    Rep S t (change (ops S) (enc S 0) (enc S 1) t d us X).val
      (Move.apply (tower S.param.ct t).free
        (Move.compile d 0 (us.map (DualColoring.point S.values)) []) x) := by
  rw [change, bind_val, schedule_points S d us valid]
  apply rowLoop_rep hx
  intro m hm
  have size : (us.map (DualColoring.point S.values)).length = t := by rw [List.length_map, len]
  rw [← size]
  cases d
  · exact Move.bwd_bounds _ m hm
  · exact Move.fwd_bounds _ m hm

private theorem rowStep_cost (T : Ops) (z0 t : Nat) (m : Move Nat) (X : Vec) :
    (rowStep T z0 t m X).cost ≤ 320*(t+1)^2 * 2^t := by
  rw [show 320*(t+1)^2 = 256*(t+1)^2 + 64*(t+1)^2 by omega]
  exact tab_bound t _ (fun _ _ => Nat.le_refl _)

private theorem rowLoop_cost (T : Ops) (z0 t : Nat) (X : Vec) (ms : List (Move Nat)) :
    (rowLoop T z0 t X ms).cost ≤ 8 + ms.length * (320*(t+1)^2 * 2^t + 8) := by
  induction ms with
  | nil => simp [rowLoop]
  | cons m ms ih =>
    have h := rowStep_cost T z0 t m (rowLoop T z0 t X ms).val
    rw [rowLoop, bind_cost, bind_cost, tick_cost, List.length_cons, Nat.succ_mul ms.length]
    omega

theorem change_cost_sharp (T : Ops) (z0 z1 t : Nat) (d : Bool) (us : List Nat) (X : Vec)
    (len : us.length = t) :
    (change T z0 z1 t d us X).cost ≤
      128*(T.q+1)*(t+1)^2 + 336*(t+1)^4 * 2^t := by
  have h := schedule_cost T z0 z1 d 0 us []
  rw [len] at h
  rw [change, bind_cost]
  refine Nat.add_le_add h (Nat.le_trans (rowLoop_cost _ _ _ _ _) ?_)
  rw [schedule_length, len, List.length_nil, Nat.add_zero]
  have m : t * (t-1) ≤ (t+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
  have pos : 1 ≤ (t+1)^2 * 2^t :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by decide))
  have u : 320*(t+1)^2 * 2^t + 8 ≤ 328*((t+1)^2 * 2^t) := by
    rw [Nat.mul_assoc 320]
    omega
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul m u) 8) ?_
  have eq : (t+1)^2 * (328*((t+1)^2 * 2^t)) = 328 * ((t+1)^4 * 2^t) := by
    rw [Nat.mul_left_comm, ← Nat.mul_assoc ((t+1)^2), ← Nat.pow_add]
  have pos' : 1 ≤ (t+1)^4 * 2^t :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by decide))
  rw [eq, Nat.mul_assoc 336]
  omega

theorem change_cost (T : Ops) (z0 z1 t : Nat) (d : Bool) (us : List Nat) (X : Vec)
    (len : us.length = t) :
    (change T z0 z1 t d us X).cost ≤ 10000*(T.q+1)*(t+1)^6 * 2^t := by
  refine Nat.le_trans (change_cost_sharp _ _ _ _ _ _ _ len) ?_
  have a : (T.q+1)*(t+1)^2 ≤ (T.q+1)*((t+1)^6 * 2^t) :=
    Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_right (Nat.succ_pos t) (by decide : 2 ≤ 6))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  have b : (t+1)^4 * 2^t ≤ (T.q+1)*((t+1)^6 * 2^t) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (Nat.succ_pos t) (by decide : 4 ≤ 6))) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  simp only [Nat.mul_assoc]
  omega

end DualColoring.Uniform
