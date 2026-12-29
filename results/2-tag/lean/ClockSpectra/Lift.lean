import ClockSpectra.Pump

/-! A stabilizer chain certificate for signed actions on five bits.

No assumption that the listed maps are bijections is needed. Each step
uses only a square, a rewriting rule for moving the current generator
to the right, and an invariant subset for the remaining generators.
-/
namespace ClockSpectra.Lift
abbrev Pt := Fin 32
structure A where
  f : Pt → Pt
  sign : Bool

def unit : A := ⟨id,false⟩
def mul (g h : A) : A := ⟨fun x => g.f (h.f x),g.sign ^^ h.sign⟩

@[simp] theorem left (g : A) : mul unit g = g := by simp [mul,unit]
@[simp] theorem right (g : A) : mul g unit = g := by simp [mul,unit]
theorem assoc (f g h : A) : mul (mul f g) h = mul f (mul g h) := by
  simp [mul]

inductive Gen (s : List A) : A → Prop
  | empty : Gen s unit
  | step {u v} : Gen s u → v ∈ s → Gen s (mul u v)

theorem Gen.join {s : List A} {u v} (h : Gen s u) (k : Gen s v) : Gen s (mul u v) := by
  induction k with
  | empty => simpa
  | step _ hv ih => rw [←assoc]; exact .step ih hv

def testEq (g h : A) := (g.sign == h.sign) &&
  (List.finRange 32).all (fun i => g.f i == h.f i)

theorem same {g h} (he : testEq g h = true) : g = h := by
  have a := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he).1
  have b : g.f = h.f := funext fun i => beq_iff_eq.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp he).2 _ (List.mem_finRange i))
  cases g;cases h;congr

def eval (s : List A) : List Nat → A
  | [] => unit
  | i::w => mul (s[i]?.getD unit) (eval s w)

theorem eval_mem (s : List A) (w) : Gen s (eval s w) := by
  induction w with
  | nil => exact .empty
  | cons i w ih =>
    rw [eval]
    apply Gen.join _ ih
    cases hi : s[i]? with
    | none => exact .empty
    | some a =>
      have ha := List.mem_of_getElem? hi
      simpa using Gen.step Gen.empty ha

structure Row where
  p : A
  x : Pt
  mask : Nat
  square : List Nat
  slide : List (List Nat)

def slideCheck (p : A) (s : List A) : List A → List (List Nat) → Bool
  | [], _ => true
  | _::_, [] => false
  | q::qs, w::ws => testEq (mul p q) (mul (eval s w) p) && slideCheck p s qs ws

theorem slide_sound {p s qs ws} (h : slideCheck p s qs ws = true) :
    ∀ q ∈ qs, ∃ u, Gen s u ∧ mul p q = mul u p := by
  induction qs generalizing ws with
  | nil => simp
  | cons q qs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [slideCheck,Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨_,eval_mem s w,same h.1⟩
      · exact ih h.2 _ ht

def mark (r : Row) (x : Pt) := r.mask.testBit x.val
def good (r : Row) (s : List A) :=
  (!mark r r.x && mark r (r.p.f r.x)) &&
    s.all (fun q => (List.finRange 32).all fun i => !mark r i || mark r (q.f i)) &&
    testEq (mul r.p r.p) (eval s r.square) &&
    slideCheck r.p s s r.slide

def valid : List Row → Bool
  | [] => true
  | r::rs => good r (rs.map Row.p) && valid rs

theorem reduce {r : Row} {s} (h : good r s = true) {g} (hg : Gen (r.p::s) g) :
    Gen s g ∨ ∃ u, Gen s u ∧ g = mul u r.p := by
  obtain ⟨⟨_,h1⟩,h2⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  have hs : Gen s (mul r.p r.p) := (same h1).symm ▸ eval_mem _ _
  induction hg with
  | empty => exact .inl .empty
  | @step u v _ hv ih =>
    rcases ih with hu|⟨y,hy,rfl⟩
    · rcases List.mem_cons.mp hv with rfl|hv
      · exact .inr ⟨_,hu,rfl⟩
      · exact .inl (.step hu hv)
    · rw [assoc]
      rcases List.mem_cons.mp hv with rfl|hv
      · exact .inl (hy.join hs)
      · obtain ⟨z,hz,hz'⟩ := slide_sound h2 _ hv
        exact .inr ⟨_,hy.join hz,by rw [hz',assoc]⟩

theorem clean {rs} (h : valid rs = true) {g} (hg : Gen (rs.map Row.p) g)
    (hf : ∀ x, g.f x = x) : g.sign = false := by
  induction rs generalizing g with
  | nil =>
    simp only [List.map_nil] at hg
    cases hg with
    | empty => rfl
    | step _ h => contradiction
  | cons r rs ih =>
    rw [valid,Bool.and_eq_true] at h
    rcases reduce h.1 hg with hg|⟨u,hu,rfl⟩
    · exact ih h.2 hg hf
    · clear hg
      have a := h.1
      simp only [good,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at a
      have keep (i) (hi : mark r i = true) : mark r (u.f i) = true := by
        clear hf
        induction hu generalizing i with
        | empty => exact hi
        | step _ hq ih =>
          apply ih
          have := a.1.1.2 _ hq i (List.mem_finRange i)
          simpa [hi] using this
      have hit : mark r ((mul u r.p).f r.x) = true := keep _ a.1.1.1.2
      rw [hf,a.1.1.1.1] at hit
      contradiction

end ClockSpectra.Lift
