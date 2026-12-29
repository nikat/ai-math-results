import HeapBounds.HighExact
import HeapBounds.ExactEndpoints

/-!
# Reduction of boundary tables by three consecutive high calls

The first run of three high calls is replaced by one and two high calls.
Both shorter rows are looked up in the same table. Their prices determine
the removed row by an integer identity checked independently in both
price columns. The recursion strictly decreases the word length.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce
open TermCheck.Payload Routing Boundary
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option Elab.async false

def cut : Word → Option (Word × Word)
  | [] => none
  | x :: xs =>
    if (x :: xs).take 3 = [true,true,true] then some ([],(x::xs).drop 3)
    else (cut xs).map fun t => (x::t.1,t.2)

theorem has_cut (a b : Word) : (cut (a ++ true::true::true::b)).isSome = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,cut]
    split
    · rfl
    · simpa only [Option.isSome_map] using ih

theorem recover_cut {w a b : Word} (h : cut w = some (a,b)) :
    w = a ++ true::true::true::b := by
  induction w generalizing a b with
  | nil => contradiction
  | cons x xs ih =>
    rw [cut] at h
    split at h
    · next e =>
      cases h
      have ht := List.take_append_drop 3 (x::xs)
      rw [e] at ht
      exact ht.symm
    · obtain ⟨⟨y,z⟩,hc,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      rw [ih hc]
      rfl

def hasLow (e : Call) := e.word.contains false
def high (e : Call) := !hasLow e
def needed (e : Call) := hasLow e && (cut e.word).isNone

theorem needed_iff (e : Call) : needed e = true ↔
    false ∈ e.word ∧ ¬∃ a b : Word, e.word = a ++ true::true::true::b := by
  rw [needed,Bool.and_eq_true,hasLow,List.contains_iff_mem]
  apply and_congr_right
  intro _
  constructor
  · intro h he
    obtain ⟨a,b,eq⟩ := he
    rw [eq] at h
    have hc := has_cut a b
    cases cut (a ++ true::true::true::b) <;> simp_all
  · intro h
    cases hc : cut e.word with
    | none => rfl
    | some z => exact False.elim (h ⟨z.1,z.2,recover_cut hc⟩)

def aligned (x y z : Slice) := decide
  (0 < x.den ∧ 0 < y.den ∧ 0 < z.den ∧
    z.num*x.den*y.den = 2*y.num*x.den*z.den - x.num*y.den*z.den)

theorem aligned_price {x y z : Slice} (h : aligned x y z = true) :
    z.real = x.real + 2*(y.real - x.real) := by
  obtain ⟨hx,hy,hz,eq⟩ := of_decide_eq_true h
  have he : (z.num:ℝ)*x.den*y.den =
      2*y.num*x.den*z.den - (x.num:ℝ)*y.den*z.den := by exact_mod_cast eq
  have nx : (x.den:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have ny : (y.den:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have nz : (z.den:ℝ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold Slice.real
  field_simp
  linarith

def find (t : List Call) (w : Word) := t.find? fun e => e.word == w

def linked (t : List Call) (e : Call) : Bool :=
  if hasLow e then
    match cut e.word with
    | none => true
    | some (a,b) =>
      match find t (a ++ true::b), find t (a ++ true::true::b) with
      | some x, some y => aligned x.first y.first e.first && aligned x.control y.control e.control
      | _, _ => false
  else true

theorem from_link {t : List Call} {e : Call} {a b : Word} (hl : linked t e = true)
    (h : hasLow e = true) (hc : cut e.word = some (a,b)) :
    ∃ x ∈ t, ∃ y ∈ t, x.word = a ++ true::b ∧ y.word = a ++ true::true::b ∧
      aligned x.first y.first e.first = true ∧ aligned x.control y.control e.control = true := by
  simp only [linked,h,ite_true,hc] at hl
  cases hx : find t (a ++ true::b) with
  | none => rw [hx] at hl; contradiction
  | some x =>
    cases hy : find t (a ++ true::true::b) with
    | none => rw [hx,hy] at hl; contradiction
    | some y =>
      rw [hx,hy] at hl
      unfold find at hx hy
      have px := List.find?_some hx
      have py := List.find?_some hy
      exact ⟨x,List.mem_of_find?_eq_some hx,y,List.mem_of_find?_eq_some hy,
        eq_of_beq px,eq_of_beq py,Bool.and_eq_true _ _ |>.mp hl⟩

def Derives (P : Call → Prop) := ∀ (x y e : Call) (a b : Word),
  x.word = a ++ true::b → y.word = a ++ true::true::b → e.word = a ++ true::true::true::b →
  aligned x.first y.first e.first = true → aligned x.control y.control e.control = true →
  P x → P y → P e

theorem complete (t : List Call) (ht : t.all (linked t) = true) {P : Call → Prop}
    (step : Derives P) (pure : ∀ e ∈ t.filter high, P e)
    (core : ∀ e ∈ t.filter needed, P e) : ∀ e ∈ t, P e := by
  suffices ∀ n : ℕ, ∀ e ∈ t, e.word.length = n → P e from
    fun e he => this _ e he rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e he hn
    cases hlo : hasLow e with
    | false => exact pure e (List.mem_filter.mpr ⟨he,by simp [high,hlo]⟩)
    | true =>
      cases hc : cut e.word with
      | none => exact core e (List.mem_filter.mpr ⟨he,by simp [needed,hlo,hc]⟩)
      | some z =>
        obtain ⟨a,b⟩ := z
        have hw := recover_cut hc
        obtain ⟨x,hx,y,hy,px,py,fp,cp⟩ :=
          from_link (List.all_eq_true.mp ht e he) hlo hc
        apply step x y e a b px py hw fp cp
        · refine ih _ ?_ x hx rfl
          simp only [px,← hn,hw,List.length_append,List.length_cons]
          omega
        · refine ih _ ?_ y hy rfl
          simp only [py,← hn,hw,List.length_append,List.length_cons]
          omega

end
end HeapBounds.Truncation.Concrete.Count.Reduce
