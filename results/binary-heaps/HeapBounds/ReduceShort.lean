import HeapBounds.ReduceChecks

/-!
# Removing high calls before the next low call

The integer equalities below hold in both tables and both price
columns. A row is reconstructed from the row with the initial high
run removed and the increment between two shorter terminal words.
The source table need not contain every word. The single exception
retained in the adaptive table has no second terminal reference.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce.Short
open TermCheck.Payload Routing
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
set_option Elab.async false

def form (i j : ℕ) : Word := List.replicate i false ++ List.replicate j true
def simple (w : Word) := [0,1,2].any fun j => w == form (w.length-j) j

theorem simple_shape {w : Word} (h : simple w = true) : ∃ i j : ℕ, j ≤ 2 ∧ w = form i j := by
  obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp h
  exact ⟨w.length-j,j,by simp at hj; omega,eq_of_beq eq⟩

def extra : Word := [false,false,false,false,false,false,true,false]
def terminal (adaptive : Bool) (e : Call) :=
  needed e && (simple e.word || (adaptive && e.word == extra))

def ready (adaptive : Bool) (e : Call) := high e || terminal adaptive e

def linear (k : ℕ) (x y u z : Slice) := decide
  (0 < x.den ∧ 0 < y.den ∧ 0 < u.den ∧ 0 < z.den ∧
    z.num*x.den*y.den*u.den =
      u.num*z.den*x.den*y.den + k*(y.num*x.den-x.num*y.den)*u.den*z.den)

theorem linear_price {k : ℕ} {x y u z : Slice} (h : linear k x y u z = true) :
    z.real = u.real + k*(y.real-x.real) := by
  obtain ⟨hx,hy,hu,hz,eq⟩ := of_decide_eq_true h
  have he : (z.num:ℝ)*x.den*y.den*u.den =
      (u.num:ℝ)*z.den*x.den*y.den + (k:ℝ)*(y.num*x.den-x.num*y.den)*u.den*z.den := by
    exact_mod_cast eq
  have nx : (x.den:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have ny : (y.den:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have nu : (u.den:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have nz : (z.den:ℝ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold Slice.real
  field_simp
  linarith

def run (a b : Word) (k : ℕ) : Word := a ++ (List.replicate k true ++ false::b)

def testRows (ad : Bool) (t : List Call) (e : Call) (a b : Word) (k : ℕ) :=
  (e.word == run a b k) &&
  match find t (a ++ [true]), find t (a ++ [true,true]), find t (a ++ false::b) with
  | some x, some y, some u =>
    ready ad x && ready ad y && needed u &&
      linear k x.first y.first u.first e.first && linear k x.control y.control u.control e.control
  | _, _, _ => false

def checkRow (ad : Bool) (t : List Call) (e : Call) : Bool :=
  if needed e && !terminal ad e then
    let a := e.word.takeWhile Bool.not
    let xs := e.word.dropWhile Bool.not
    if xs.take 2 == [true,true] then testRows ad t e a (xs.drop 3) 2
    else testRows ad t e a (xs.drop 2) 1
  else true

theorem found {t : List Call} {w : Word} {e : Call} (h : find t w = some e) :
    e ∈ t ∧ e.word = w := by
  unfold find at h
  have p := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h,eq_of_beq p⟩

def Propagates (P : Call → Prop) := ∀ (x y u e : Call) (a b : Word) (k : ℕ), k = 1 ∨ k = 2 →
  x.word = a ++ [true] → y.word = a ++ [true,true] →
  u.word = a ++ false::b → e.word = run a b k →
  linear k x.first y.first u.first e.first = true →
  linear k x.control y.control u.control e.control = true →
  P x → P y → P u → P e

theorem useRows {ad : Bool} {t : List Call} {e : Call} {P : Call → Prop} (step : Propagates P)
    (hp : ∀ x ∈ t.filter (ready ad), P x)
    (ih : ∀ u ∈ t.filter needed, u.word.length < e.word.length → P u)
    (a b : Word) (k : ℕ) (hk : k = 1 ∨ k = 2) (h : testRows ad t e a b k = true) : P e := by
  rw [testRows,Bool.and_eq_true] at h
  obtain ⟨he,r⟩ := h
  have hw := eq_of_beq he
  cases hx : find t (a ++ [true]) with
  | none => rw [hx] at r; contradiction
  | some x =>
    cases hy : find t (a ++ [true,true]) with
    | none => rw [hx,hy] at r; contradiction
    | some y =>
      cases hu : find t (a ++ false::b) with
      | none => rw [hx,hy,hu] at r; contradiction
      | some u =>
        rw [hx,hy,hu] at r
        simp only [Bool.and_eq_true] at r
        obtain ⟨⟨⟨⟨px,py⟩,pu⟩,fst⟩,snd⟩ := r
        obtain ⟨mx,ex⟩ := found hx
        obtain ⟨my,ey⟩ := found hy
        obtain ⟨mu,eu⟩ := found hu
        apply step x y u e a b k hk ex ey eu hw fst snd
          (hp x (List.mem_filter.mpr ⟨mx,px⟩)) (hp y (List.mem_filter.mpr ⟨my,py⟩))
        apply ih u (List.mem_filter.mpr ⟨mu,pu⟩)
        simp only [eu,hw,run,List.length_append,List.length_cons,List.length_replicate]
        omega

theorem propagate (ad : Bool) (t : List Call) (cert : t.all (checkRow ad t) = true)
    {P : Call → Prop} (step : Propagates P) (hh : ∀ e ∈ t.filter high, P e)
    (hc : ∀ e ∈ t.filter (terminal ad), P e) : ∀ e ∈ t.filter needed, P e := by
  have hp : ∀ x ∈ t.filter (ready ad), P x := by
    intro x hx
    obtain ⟨m,r⟩ := List.mem_filter.mp hx
    rw [ready,Bool.or_eq_true] at r
    exact r.elim (fun h => hh x (List.mem_filter.mpr ⟨m,h⟩))
      (fun h => hc x (List.mem_filter.mpr ⟨m,h⟩))
  suffices ∀ n : ℕ, ∀ e ∈ t.filter needed, e.word.length = n → P e from fun e he => this _ e he rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e he hn
    obtain ⟨m,r⟩ := List.mem_filter.mp he
    cases h : terminal ad e with
    | true => exact hc e (List.mem_filter.mpr ⟨m,h⟩)
    | false =>
      have f : ∀ u ∈ t.filter needed, u.word.length < e.word.length → P u := by
        intro u hu hlt
        rw [hn] at hlt
        exact ih _ hlt u hu rfl
      have test := List.all_eq_true.mp cert e m
      simp only [checkRow,r,h,Bool.not_false,Bool.and_self,ite_true] at test
      split at test
      · exact useRows step hp f _ _ 2 (Or.inr rfl) test
      · exact useRows step hp f _ _ 1 (Or.inl rfl) test

end
end HeapBounds.Truncation.Concrete.Count.Reduce.Short
