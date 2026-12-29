import ClockSpectra.TraceFour

/-!
# Two levels of stripes in the one/four pair

In each coordinate, the two grandchildren below that coordinate must
have matching B-counts modulo two. A second congruence compares the
two coordinates. It uses identity words only, so no finite group
enumeration or depth bound is needed.
-/
namespace ClockSpectra.Trace.Four
variable {P : Rules} {w : Word}

def visits (P : Rules) (w : Word) (x y : Bool) :=
  (stripe y (sweep P x w)).count 1

def row (P : Rules) (x : Bool) := visits P (P 1) x false

theorem visit_sum (h : Pattern P) (i : Fin 3) (x : Bool) :
    visits P (P i) x false + visits P (P i) x true = (stripe x (P i)).count 0 := by
  unfold visits
  rw [Binary.count_stripe,sweep_stripe]
  exact (expansions h _).2.1

theorem visit_add (P : Rules) (a b : Word) (x y : Bool) :
    visits P (a ++ b) x y = visits P a x y +
    visits P b (x ^^ ClockSpectra.parity a) (y ^^ ClockSpectra.parity (sweep P x a)) := by
  unfold visits
  rw [sweep_append,stripe_append,List.count_append]

theorem origin (h : Pattern P) (hr : (stripe false (P 1)).count 0 % 2 = 0)
    (i : Fin 3) (x y : Bool) :
    visits P (P i) x y % 2 = (row P x * [i].count 1) % 2 := by
  have he := visit_sum h i x
  have ht := Binary.count_stripe 0 (P i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [h.aa] at ht
    change _ = (row P x * 0) % 2
    cases x <;> cases y <;> omega
  · change _ = (visits P (P 1) x false * 1)%2
    rw [h.ba] at ht
    cases x <;> cases y <;> omega
  · rw [h.copy] at ht
    change _ + _ = 0 at ht
    change _ = (row P x * 0) % 2
    rw [h.copy] at he ⊢
    cases x <;> cases y <;> omega

def total (P : Rules) := row P false + row P true

theorem both (h : Pattern P) (hr : (stripe false (P 1)).count 0 % 2 = 0)
    (w : Word) (y z : Bool) :
    (visits P (w.flatMap P) false y + visits P (w.flatMap P) true z) % 2 =
      (total P * w.count 1) % 2 := by
  induction w generalizing y z with
  | nil => simp [visits,sweep,stripe]
  | cons i w ih =>
    have h₁ := origin h hr i false y
    have h₂ := origin h hr i true z
    have he : (i::w).count 1 = [i].count 1 + w.count 1 := by
      rw [List.count_cons,List.count_cons,List.count_nil]; omega
    rw [List.flatMap_cons,visit_add,visit_add,he,Nat.mul_add]
    conv => rhs; lhs; lhs; unfold total; rw [Nat.add_mul]
    generalize (y ^^ ClockSpectra.parity (sweep P false (P i))) = f
    generalize (z ^^ ClockSpectra.parity (sweep P true (P i))) = g
    cases ClockSpectra.parity (P i)
    · have := ih f g
      simp only [Bool.xor_false]
      omega
    · have := ih g f
      simp only [Bool.xor_true,Bool.not_true,Bool.not_false]
      omega

theorem neither (h : Pattern P) (hr : (stripe false (P 1)).count 0 % 2 = 0)
    (hr' : ∀ x, row P x % 2 = 0) (w : Word) (x y : Bool) :
    visits P (w.flatMap P) x y % 2 = 0 := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    have he := origin h hr i x y
    rw [m2,hr',Nat.zero_mul] at he
    rw [List.flatMap_cons,visit_add]
    have := ih (x ^^ ClockSpectra.parity (P i)) (y ^^ ClockSpectra.parity (sweep P x (P i)))
    omega


def Good (P : Rules) (w : Word) := Realizes P (w.flatMap P) zero
def subword (P : Rules) (w : Word) (x : Bool) := stripe x (w.flatMap P)
def degree (P : Rules) (w : Word) :=
  w.length + extraA P * w.count 0 + extraB P * w.count 1

theorem Good.step (hw : Good P w) (x : Bool) : Good P (subword P w x) := by
  unfold Good subword
  rw [← sweep_stripe]
  exact realizes_step hw x

theorem Good.len (hw : Good P w) (h : Pattern P) (x : Bool) :
    2*(subword P w x).length = degree P w := by
  unfold subword degree
  rw [← (expansions h w).2.2]
  have he : ClockSpectra.parity (w.flatMap P) = false := hw.2 []
  simp [ClockSpectra.parity,-List.length_flatMap] at he
  have := stripe_lengths (w.flatMap P)
  cases x <;> omega

theorem Good.base (hw : Good P w) (h : Pattern P) (hv : extraB P % 2 = 1) :
    w.count 0 % 2 = 0 ∧ w.length % 2 = w.count 1 % 2 := by
  have hs : StripeLaw P (fun _ _ _ _ => True) := by intro _ _; trivial
  have ht := identity_steps h hs ⟨trivial,fun _ _ _ _ _ _ _ _ _ _ => trivial⟩
  have ha : identities P (w.count 0) (w.count 1) w.length := ⟨w,rfl,rfl,rfl,hw⟩
  have hb := left_even ht hv ha
  have hc := parity ht ha
  rw [hv] at hc
  rcases (show extraA P % 2 = 0 ∨ extraA P % 2 = 1 by omega) with he|he <;>
    rw [he] at hc <;> omega

theorem Good.visit (hw : Good P w) (h : Pattern P) (hv : extraB P % 2 = 1) (x : Bool) :
    degree P (subword P w x) % 4 = (2 * visits P (w.flatMap P) x false) % 4 := by
  unfold visits
  rw [sweep_stripe]
  change _ = (2*(subword P (subword P w x) false).count 1)%4
  have := ((hw.step x).step false).base h hv
  have := (hw.step x).len h false
  omega

theorem Good.relation (hw : Good P w) (h : Pattern P) (hv : extraB P % 2 = 1)
    (hr : (stripe false (P 1)).count 0 % 2 = 0) :
    (degree P w + extraB P * w.count 0) % 4 = (2 * (total P * w.count 1)) % 4 := by
  have ha := hw.visit h hv false
  have hb := hw.visit h hv true
  have hc := both h hr w false false
  have hd := hw.len h false
  have he := hw.len h true
  let a := subword P w false
  let b := subword P w true
  have hx : a.count 0 + b.count 0 = 4*w.count 1 :=
    (Binary.count_stripe 0 _).trans (expansions h w).1
  have hy : a.count 1 + b.count 1 = w.count 0 :=
    (Binary.count_stripe 1 _).trans (expansions h w).2.1
  have h1 : extraA P*a.count 0 + extraA P*b.count 0 = 4*(extraA P*w.count 1) := by
    rw [← Nat.mul_add,hx,Nat.mul_left_comm]
  have h2 : extraB P*a.count 1 + extraB P*b.count 1 = extraB P*w.count 0 := by
    rw [← Nat.mul_add,hy]
  change 2*a.length = degree P w at hd
  change 2*b.length = degree P w at he
  have heq : degree P a + degree P b = degree P w + extraB P * w.count 0 + 4*(extraA P*w.count 1) := by
    unfold degree
    unfold degree at hd he
    omega
  have hm : (degree P a + degree P b) % 4 = (2 * (total P * w.count 1)) % 4 := by
    rw [Nat.add_mod,ha,hb,← Nat.add_mod,← Nat.mul_add,Nat.mul_comm]
    have heven (m n : Nat) (h : m%2 = n%2) : (m*2)%4=(2*n)%4 := by
      omega
    exact heven _ _ hc
  rw [heq,Nat.add_mul_mod_self_left] at hm
  exact hm

end ClockSpectra.Trace.Four
