import DualColoring.WordRAM
import DualColoring.Field

/-!
# Uniform construction of the word arithmetic tables

The executable generator receives only the input order n. It starts with
two four-entry arrays and constructs the next pair using the current pair.
The field tower is used solely to prove agreement of the generated codes
and tables with the arithmetic semantics.

The layout of a pair (lo, hi) is hi + q * lo. All divisions and remainders
in the generator have power-of-two divisors on reachable states.
-/

-- Keep the specialized tower opaque to elaboration and symbol indexing.
attribute [local irreducible] DualColoring.Binary.sampleField

namespace DualColoring.Uniform
open Binary RAM.Word Lean.Grind

structure CodeField where
  tab : Tables
  zero : Nat
  one : Nat
  d : Nat

/-- Specification for a tower level. -/
def represent (S : Supply) : CodeField :=
  ⟨tables S, enc S 0, enc S 1, enc S S.param.d⟩

def seed : CodeField := ⟨⟨2, #[0,1,1,0], #[0,0,0,1]⟩, 0, 1, 1⟩

private theorem rows_at {F : Type} [Field F] (p : Parameter F)
    (as bs : List F) (x y : F) (i j : Nat)
    (hx : as[i]? = some x) (hy : bs[j]? = some y) :
    (as.flatMap fun a => bs.map (fun b => (⟨a,b⟩ : Quad p)))[address bs.length i j]? =
      some ⟨x,y⟩ := by
  induction as generalizing i with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      have eq : a = x := by simpa using hx
      have lt : j < bs.length := (List.getElem?_eq_some_iff.mp hy).1
      subst a
      rw [address, Nat.mul_zero, Nat.add_zero, List.getElem?_append_left
        (by rwa [List.length_map]), List.getElem?_map, hy]
      rfl
    | succ i =>
      rw [address, Nat.mul_succ, List.getElem?_append_right
        (by rw [List.length_map]; omega), List.length_map]
      rw [show j + (bs.length*i + bs.length) - bs.length = address bs.length i j by
        unfold address; omega]
      exact ih i hx

private theorem values_at (S : Supply) (x : S.carrier) : S.values[enc S x]? = some x := by
  have h := decode_enc S x
  rw [decode, List.getElem?_eq_getElem (enc_lt S x), Option.getD_some] at h
  rw [List.getElem?_eq_getElem (enc_lt S x), h]

theorem enc_pair (S : Supply) (x : Quad S.param) :
    enc (extend S) x = address S.values.length (enc S x.lo) (enc S x.hi) := by
  let k := address S.values.length (enc S x.lo) (enc S x.hi)
  have eq : (extend S).values[k]? = some x :=
    rows_at S.param S.values S.values x.lo x.hi _ _ (values_at S x.lo) (values_at S x.hi)
  have h : decode (extend S) k = x := by rw [decode, eq]; rfl
  have lt : k < (extend S).values.length := (List.getElem?_eq_some_iff.mp eq).1
  exact (congrArg (enc (extend S)) h.symm).trans (enc_decode _ lt)

theorem seed_eq : seed = represent start := by rfl

/-- Generate corresponding cells of both arrays. The product h is reused. -/
def cell (W : CodeField) (i j : Nat) : Nat × Nat :=
  let q := W.tab.q
  let u := i / q
  let v := i % q
  let s := j / q
  let r := j % q
  let add := lookup W.tab false
  let mul := lookup W.tab true
  let h := mul v r
  (address q (add u s) (add v r),
    address q (add (mul u s) (mul W.d h)) (add (add (mul u r) (mul v s)) h))

private theorem split_code (S : Supply) (x : Quad S.param) :
    enc (extend S) x / S.values.length = enc S x.lo ∧
    enc (extend S) x % S.values.length = enc S x.hi := by
  have h := enc_lt S x.hi
  exact (Nat.div_mod_unique (Nat.zero_lt_of_lt h)).mpr ⟨(enc_pair S x).symm,h⟩

theorem cell_eq (S : Supply) (x y : Quad S.param) :
    cell (represent S) (enc (extend S) x) (enc (extend S) y) =
      (enc (extend S) (x+y), enc (extend S) (x*y)) := by
  have hq : (tables S).q = S.values.length := rfl
  simp only [cell, represent, hq, (split_code S x).1, (split_code S x).2,
    (split_code S y).1, (split_code S y).2, lookup_enc, Bool.false_eq_true, ↓reduceIte]
  rw [enc_pair S (x+y), enc_pair S (x*y)]
  rfl

structure Buffer where
  add : Array Nat
  mul : Array Nat
  ticks : Nat

def entry (W : CodeField) (k : Nat) : Nat × Nat :=
  let r := W.tab.q * W.tab.q
  cell W (k / r) (k % r)

/-- Per entry pair charge ten lookups at four operations each, seven
operations for the row and component splits, four for packing both
outputs, two writes, and eleven for loop control and indexing. -/
def pushPair (W : CodeField) (buf : Buffer) (k : Nat) : Buffer :=
  let pair := entry W k
  ⟨buf.add.push pair.1, buf.mul.push pair.2, buf.ticks + 64⟩

def fill (W : CodeField) (count : Nat) : Buffer :=
  (List.range count).foldl (pushPair W) ⟨#[],#[],8⟩

theorem fill_eq (W : CodeField) (count : Nat) :
    fill W count =
      ⟨Array.ofFn (fun k : Fin count => (entry W k.val).1),
        Array.ofFn (fun k : Fin count => (entry W k.val).2), 8 + 64*count⟩ := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have eq : fill W (n+1) = pushPair W (fill W n) n := by
      rw [fill, List.range_succ, List.foldl_append]; rfl
    rw [eq, ih, Array.ofFn_succ (n := n), Array.ofFn_succ (n := n),
        Nat.mul_succ, ← Nat.add_assoc]
    rfl

theorem entry_eq (S : Supply) {k : Nat} (h : k < (extend S).values.length^2) :
    let q := (extend S).values.length
    let x := decode (extend S) (k / q)
    let y := decode (extend S) (k % q)
    entry (represent S) k =
      (enc (extend S) (x+y), enc (extend S) (x*y)) := by
  let q := (extend S).values.length
  have pos : 0 < q := Nat.zero_lt_of_lt (enc_lt (extend S) 0)
  have hi : k / q < q := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.pow_two] at h)
  have hj : k % q < q := Nat.mod_lt _ pos
  have eq := cell_eq S (decode (extend S) (k/q)) (decode (extend S) (k%q))
  rw [enc_decode _ hi, enc_decode _ hj] at eq
  change cell (represent S) (k / (S.values.length * S.values.length))
      (k % (S.values.length * S.values.length)) = _
  rw [← extend_length S]
  exact eq

def grow (W : CodeField) : CodeField × Nat :=
  let q := W.tab.q
  let r := q*q
  let both := fill W (r*r)
  (⟨⟨r, both.add, both.mul⟩, address q W.zero W.zero,
    address q W.one W.zero, address q W.zero W.d⟩, both.ticks + 16)

private theorem fill_exact (S : Supply) :
    fill (represent S) ((extend S).values.length^2) =
      ⟨(tables (extend S)).add, (tables (extend S)).mul,
        8 + 64 * (extend S).values.length^2⟩ := by
  rw [fill_eq]
  have ha : Array.ofFn (fun k : Fin ((extend S).values.length^2) =>
      (entry (represent S) k.val).1) = (tables (extend S)).add := by
    unfold tables makeTable
    apply congrArg Array.ofFn
    funext k
    rw [entry_eq S k.isLt]
  have hm : Array.ofFn (fun k : Fin ((extend S).values.length^2) =>
      (entry (represent S) k.val).2) = (tables (extend S)).mul := by
    unfold tables makeTable
    apply congrArg Array.ofFn
    funext k
    rw [entry_eq S k.isLt]
  rw [ha, hm]

theorem grow_eq (S : Supply) :
    grow (represent S) =
      (represent (extend S), 24 + 64 * (extend S).values.length^2) := by
  have hq : (represent S).tab.q * (represent S).tab.q = (extend S).values.length :=
    (extend_length S).symm
  simp only [grow, hq, ← Nat.pow_two, fill_exact]
  have h0 := enc_pair S 0
  have h1 := enc_pair S 1
  have hd := enc_pair S (nextParam S.param).d
  have eq : 8 + 64 * (extend S).values.length^2 + 16 =
      24 + 64 * (extend S).values.length^2 := by omega
  rw [eq]
  simp only [represent]
  erw [h0, h1, hd]
  rfl

/-- Fuel is only a termination bound. Initialization of each level is
charged inside grow. The loop itself charges eight steps per test. -/
def climb (target : Nat) : Nat → CodeField → CodeField × Nat
  | 0, W => (W,8)
  | k+1, W =>
    if W.tab.q < target then
      let next := grow W
      let last := climb target k next.1
      (last.1, 8 + next.2 + last.2)
    else (W,8)

/-- The only external input is n. The fixed initialization includes the
eight entries of the base tables and calculation of the threshold. -/
def generate (n : Nat) : CodeField × Nat :=
  let target := (n+1) * 128
  let last := climb target target seed
  (last.1, 32 + last.2)

theorem climb_eq (target k : Nat) (S : Supply) :
    (climb target k (represent S)).1 = represent (ensure target k S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    have hq : (represent S).tab.q = S.values.length := rfl
    rw [climb, hq, ensure]
    by_cases lt : S.values.length < target
    · rw [if_pos lt, if_pos lt, grow_eq]
      exact ih (extend S)
    · rw [if_neg lt, if_neg lt]

theorem generate_eq (n : Nat) : (generate n).1 = represent (sampleField n) := by
  simp only [generate, sampleField, seed_eq, climb_eq, Nat.mul_comm (n+1) 128]

private theorem repr_fields {W : CodeField} {S : Supply} (h : W = represent S) :
    W.tab = tables S ∧ W.tab.q = S.values.length ∧ W.zero = enc S 0 ∧ W.one = enc S 1 := by
  subst W
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem generate_tables (n : Nat) : (generate n).1.tab = tables (sampleField n) :=
  (repr_fields (generate_eq n)).1

theorem generate_order (n : Nat) : (generate n).1.tab.q = (sampleField n).values.length :=
  (repr_fields (generate_eq n)).2.1

theorem generate_zero (n : Nat) : (generate n).1.zero = enc (sampleField n) 0 :=
  (repr_fields (generate_eq n)).2.2.1

theorem generate_one (n : Nat) : (generate n).1.one = enc (sampleField n) 1 :=
  (repr_fields (generate_eq n)).2.2.2

private theorem grow_meter (W : CodeField) :
    (grow W).1.tab.q = W.tab.q^2 ∧ (grow W).2 = 24 + 64 * (W.tab.q^2)^2 := by
  simp only [grow, fill_eq, Nat.pow_two]
  exact ⟨trivial, by omega⟩

/-- Amortize the entire tower against the last two tables. -/
theorem climb_cost (target k : Nat) (W : CodeField) (lo : 2 ≤ W.tab.q) :
    (climb target k W).2 + 128*W.tab.q^2 ≤
      8 + 128*(climb target k W).1.tab.q^2 := by
  induction k generalizing W with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [climb]
    by_cases lt : W.tab.q < target
    · rw [if_pos lt]
      obtain ⟨size,cost⟩ := grow_meter W
      have four : 4 ≤ W.tab.q^2 := Nat.pow_le_pow_left lo 2
      have past := ih (grow W).1 (by omega)
      rw [size] at past
      have step : 4 * W.tab.q^2 ≤ (W.tab.q^2)^2 :=
        Nat.le_trans (Nat.mul_le_mul_right _ four) (Nat.le_of_eq (Nat.pow_two _).symm)
      dsimp only
      omega
    · rw [if_neg lt]; exact Nat.le_refl _

private theorem seed_cost (m : Nat) :
    32 + (climb m m seed).2 ≤ 128*(climb m m seed).1.tab.q^2 := by
  have h := climb_cost m m seed (Nat.le_refl _)
  rw [show seed.tab.q = 2 by rfl] at h
  omega

theorem generate_cost (n : Nat) :
    (generate n).2 ≤ 128 * (sampleField n).values.length^2 := by
  rw [← generate_order n]
  simp only [generate]
  exact seed_cost ((n+1)*128)

theorem generate_bound (n : Nat) : (generate n).2 ≤ 2^35 * (n+1)^4 := by
  refine Nat.le_trans (generate_cost n)
    (Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (sample_bounds n).2 2)) ?_)
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.le_refl _

/-- Identity coordinates for every available label. -/
theorem label_code (S : Supply) {i : Nat} (h : i < S.values.length) :
    enc S (point S.values i) = i := enc_decode S h

private def Canonical (W : CodeField) : Prop :=
  W.zero = 0 ∧ 2*W.one = W.tab.q ∧ W.d = 1

private theorem grow_codes {W : CodeField} (h : Canonical W) :
    Canonical (grow W).1 := by
  obtain ⟨h0,h1,hd⟩ := h
  simp only [Canonical,grow,address,h0,hd,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
  rw [Nat.mul_left_comm, h1]
  exact ⟨trivial,rfl,trivial⟩

private theorem climb_codes (m k : Nat) (W : CodeField) (h : Canonical W) :
    Canonical (climb m k W).1 := by
  induction k generalizing W with
  | zero => exact h
  | succ k ih =>
    rw [climb]
    split
    · exact ih _ (grow_codes h)
    · exact h

private theorem canonical_codes {W : CodeField} (h : Canonical W) :
    W.zero = 0 ∧ W.one = W.tab.q / 2 ∧ W.d = 1 := by
  obtain ⟨h0,h1,hd⟩ := h
  exact ⟨h0, by rw [←h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)], hd⟩

theorem generate_codes (n : Nat) :
    (generate n).1.zero = 0 ∧
      (generate n).1.one = (generate n).1.tab.q / 2 ∧
      (generate n).1.d = 1 := by
  have h : Canonical (generate n).1 := by
    simp only [generate]
    exact climb_codes ((n+1)*128) ((n+1)*128) seed ⟨rfl,rfl,rfl⟩
  exact canonical_codes h

end DualColoring.Uniform
