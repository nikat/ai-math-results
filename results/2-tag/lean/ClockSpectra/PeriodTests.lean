import ClockSpectra.PeriodAction
/-! Consecutive identities and masks supported on two low bits. -/
namespace ClockSpectra.PeriodTable
open Profile Linear Same
variable {P : Rules} {d : Nat}

def goal (d : Nat) : V (Coord d)
  | none => 1
  | some _ => 0

theorem together {a b : Nat} {u v : Block d → Int} :
    goal d = plus (lane false (a * (-1 : Int)) u) (lane true (b * (1 : Int)) v) ↔
    b = a+1 ∧ (∀ x, u x = 0) ∧ (∀ x, v x = 0) := by
  constructor
  · intro h
    have e := congrFun h none
    simp [goal,plus,lane] at e
    refine ⟨by omega,?_,?_⟩
    · intro x;simpa [goal,plus,lane] using (congrFun h (some (false,x))).symm
    · intro x;simpa [goal,plus,lane] using (congrFun h (some (true,x))).symm
  · rintro ⟨rfl,hu,hv⟩
    funext i
    rcases i with _|⟨c,x⟩
    · simp [goal,plus,lane];omega
    · simp [goal,plus,lane,hu,hv]

theorem lane_zero {a : Nat} {u : Block d → Int} :
    lane false (a * (0 : Int)) u = nilV ↔ ∀ x, u x = 0 := by
  constructor
  · intro h x;simpa [nilV,lane] using congrFun h (some (false,x))
  · intro hu
    funext i
    rcases i with _|⟨c,x⟩ <;> simp [nilV,lane,hu]

namespace ShiftChart
variable (C : ShiftChart P) (hb : ∀ i, Bounded P (P i))

theorem identity_iff (w : List (Fin 3)) (h : ∀ i, Bounded P (P i)) :
    Realizes P (w.flatMap P) zero ↔ C.send id w = id ∧ ∀ x, C.offsetSum id w x = 0 :=
  C.physical_iff h (fun x p => by funext i;simp [zero,add]) w

def pulseTest : Bool :=
  member (coords C.d) (Linear.prod (C.sums false (-1) id) (C.sums true 1 id)) (goal C.d)

include hb in
theorem pulse_iff : C.pulseTest = true ↔ spectrum P pulse := by
  rw [pulseTest,member_iff,hit_prod,pulse_iff_consecutive]
  simp only [sums_iff,TokenLength]
  constructor
  · rintro ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,e⟩
    obtain ⟨el,h₁,h₂⟩ := together.mp e
    exact ⟨_,⟨_,rfl,(C.identity_iff u hb).mpr ⟨hu,h₁⟩⟩,
      _,el,(C.identity_iff v hb).mpr ⟨hv,h₂⟩⟩
  · rintro ⟨_,⟨u,rfl,hu⟩,v,el,hv⟩
    obtain ⟨eu,h₁⟩ := (C.identity_iff _ hb).mp hu
    obtain ⟨ev,h₂⟩ := (C.identity_iff _ hb).mp hv
    exact ⟨_,_,⟨u,eu,rfl⟩,⟨v,ev,rfl⟩,together.mpr ⟨el,h₁,h₂⟩⟩

def toggle (a b : Bool) : List Bool → List Bool
  | x::y::l => (x ^^ a)::(y ^^ b)::l
  | l => l

theorem toggle_len (a b : Bool) (l : List Bool) : (toggle a b l).length = l.length := by
  match l with
  | [] | [_] | _::_::_ => rfl

def routing (a b : Bool) (x : Block d) : Block d :=
  ⟨toggle a b x.val,(toggle_len ..).trans x.property⟩

def low (a b : Bool) := prepend a (prepend b zero)

theorem toggle_ok (a b : Bool) (x : Block C.d) (p : Mask) :
    add (put x p) (low a b) = put (routing a b x) p := by
  obtain ⟨l,hl⟩ := x
  have := C.deep
  match l with
  | [] => simp at hl;omega
  | [_] => simp at hl;omega
  | x::y::l =>
    funext i
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      change (putList l p i ^^ false) = putList l p i
      simp

def suffixTest (a b : Bool) : Bool :=
  member (coords C.d) (C.sums false 0 (routing a b)) nilV

include hb in
theorem suffix_iff (a b : Bool) :
    C.suffixTest a b = true ↔ ∃ j, TokenLength P (low a b) j := by
  rw [suffixTest,member_iff,sums_iff]
  simp only [lane_zero,TokenLength,C.physical_iff hb (C.toggle_ok a b)]
  constructor
  · rintro ⟨w,h⟩;exact ⟨_,w,rfl,h⟩
  · rintro ⟨_,w,rfl,h⟩;exact ⟨w,h⟩
end ShiftChart
end ClockSpectra.PeriodTable

