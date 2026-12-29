import HeapBounds.Entries

/-! # Rounding from unweighted charges

Check the original integer arrays using cross multiplication on
unrounded rationals. The certificate does not use floating point.
Grid data and per-word prices are kept separate. -/

open HeapBounds.TermCheck HeapBounds.Truncation HeapBounds.Truncation.Routing
  HeapBounds.Truncation.Routing.Sparse
namespace HeapBounds.TermCheck.Payload

set_option maxRecDepth 4000
set_option maxHeartbeats 600000

/-- The integer sign belongs to the numerator. No fractions need
normalization while checking a list of input prices. -/
structure Slice where
  num : ℤ
  den : ℕ

def Slice.mul (r q : Slice) : Slice := ⟨r.num * q.num, r.den * q.den⟩
def Slice.neg (r : Slice) : Slice := ⟨-r.num, r.den⟩

/-- The strict upper bound checks rounding towards minus infinity. -/
def test (z : ℤ) (r : Slice) : Bool :=
  decide (0 < r.den ∧ z*(r.den:ℤ) ≤ 10^32*r.num ∧ 10^32*r.num < (z+1)*(r.den:ℤ))

def check : List ℤ → List Slice → Bool
  | [], [] => true
  | z::zs, r::rs => test z r && check zs rs
  | _, _ => false

/-- Single-block observations. The first price is for ordinary
formation or the changed visit, the second is the control price. -/
structure Call where
  word : Word
  units : ℕ
  first : Slice
  control : Slice

namespace Call
def pair (e : Call) := (e.word, e.units)
def base (e : Call) : Slice :=
  Slice.mul ⟨e.units,2^112 * 64⟩ e.first
def changed (e : Call) : List Slice :=
  if e.word = [] then [] else
    let a : Slice := ⟨5277102221 * (e.units:ℤ),1482773748750 * 64 * 2^112⟩
    [a.mul e.first, a, (a.mul e.control).neg]
end Call

def code (w : Word) := w.foldl (fun a b => 2*a + b.toNat) 1

abbrev Tagged := ℕ × Word × ℕ

def place (a : Tagged) : List Tagged → List Tagged
  | [] => [a]
  | b :: l => if a.1 ≤ b.1 then a :: b :: l else b :: place a l

def arrange : List (Word × ℕ) → List Tagged
  | [] => []
  | h :: t => place (code h.1,h) (arrange t)

def ordered (t : List Call) := (arrange (t.map Call.pair)).map Prod.snd

theorem place_perm (a : Tagged) (l : List Tagged) :
    (place a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b t ih =>
    rw [place]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)

theorem arrange_perm (l : List (Word × ℕ)) :
    ((arrange l).map Prod.snd).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons b t ih =>
    rw [arrange]
    exact ((place_perm _ _).map Prod.snd).trans (ih.cons b)

/-- One retained signed upper-stage multiplier and one exact unweighted
price. For the roots we use the same two-factor convention. -/
structure Endpoint where
  factor : Slice
  cost : Slice

def Endpoint.term (x : Endpoint) : Slice := x.factor.mul x.cost

noncomputable section

def Slice.real (r : Slice) : ℝ := (r.num:ℝ)/r.den

theorem Slice.real_mul (r q : Slice) : (r.mul q).real = r.real * q.real := by
  simp only [Slice.mul, Slice.real, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem Slice.real_neg (r : Slice) : r.neg.real = -r.real := by
  simp [Slice.neg,Slice.real,neg_div]

theorem test_sound {z : ℤ} {r : Slice} (h : test z r = true) : bracket z r.real := by
  obtain ⟨pos,l,u⟩ := of_decide_eq_true h
  have hd : (0:ℝ) < r.den := by exact_mod_cast pos
  unfold bracket Slice.real
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hd).2
    exact_mod_cast l
  · apply (div_le_iff₀ hd).2
    exact_mod_cast u.le

theorem sound {zs : List ℤ} {rs : List Slice} (h : check zs rs = true) :
    List.Forall₂ bracket zs (rs.map Slice.real) := by
  induction zs generalizing rs with
  | nil =>
    cases rs with
    | nil => exact .nil
    | cons => simp [check] at h
  | cons z l ih =>
    cases rs with
    | nil => simp [check] at h
    | cons r m =>
      simp only [check,Bool.and_eq_true] at h
      exact .cons (test_sound h.1) (ih h.2)

theorem matches_of {zs : List ℤ} {rs : List Slice} {xs : List ℝ} (h : check zs rs = true)
    (p : xs.Perm (rs.map Slice.real)) : Matches zs xs := ⟨_,p,sound h⟩

theorem base_real (e : Call) : e.base.real =
    ((e.units:ℝ) / 2^112 * e.first.real) / 64 := by
  rw [Call.base,Slice.real_mul]
  simp only [Slice.real,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem changed_real (e : Call) (p : Switch 5 1)
    (ha : e.word ≠ [] → p.after.total e.word = e.first.real)
    (hb : e.word ≠ [] → p.before.total e.word = e.control.real) :
    (changeAtoms p e.pair).Perm (e.changed.map Slice.real) := by
  by_cases hw : e.word = []
  · simp [changeAtoms,Call.changed,Call.pair,hw]
  have hx : (Slice.mk (5277102221 * (e.units:ℤ)) (1482773748750 * 64 * 2^112)).real =
      scale5 * ((e.units:ℝ)/2^112) := by
    simp only [scale5,Slice.real,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp only [Call.pair,changeAtoms,Call.changed,hw,ite_false,ha hw,hb hw,List.map_cons,
    List.map_nil,Slice.real_mul,Slice.real_neg,hx]
  exact List.Perm.swap _ _ _

theorem ordered_perm (t : List Call) : (ordered t).Perm (t.map Call.pair) :=
  arrange_perm _

theorem base_perm (p : Visits 5 1 51) (t : List Call)
    (grid : (sparseRun 5 14).Perm (ordered t))
    (prices : ∀ e ∈ t, p.total e.word = e.first.real) :
    (baseAtoms p).Perm (((t.map Call.base).map Slice.real) ++ [b63/64,fixed 50]) := by
  let f : Word × ℕ → ℝ := fun e => ((e.2:ℝ) / 2^112 * p.total e.1) / 64
  have hs := (grid.trans (ordered_perm t)).map f
  have hm : (t.map Call.pair).map f = (t.map Call.base).map Slice.real := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply,f,Call.pair,prices e he,base_real]
  rw [hm] at hs
  rw [baseAtoms]
  apply (hs.cons (b63/64) |>.cons (fixed 50)).trans
  apply (List.Perm.swap _ _ _).trans
  exact List.perm_append_comm (l₁ := [b63/64,fixed 50])

theorem changed_perm (p : Switch 5 1) (t : List Call)
    (grid : (sparseRun 5 13).Perm (ordered t))
    (prices : ∀ e ∈ t, e.word ≠ [] →
      p.after.total e.word = e.first.real ∧ p.before.total e.word = e.control.real) :
    (fiveAtoms p).Perm ((t.flatMap Call.changed).map Slice.real) := by
  have hp := (grid.trans (ordered_perm t)).flatMap_right (changeAtoms p)
  apply hp.trans
  rw [List.flatMap_map,List.map_flatMap]
  apply List.Perm.flatMap_left
  intro e he
  exact changed_real e p (fun h => (prices e he h).1) (fun h => (prices e he h).2)

end
end HeapBounds.TermCheck.Payload

#print axioms HeapBounds.TermCheck.Payload.test_sound
#print axioms HeapBounds.TermCheck.Payload.base_perm
#print axioms HeapBounds.TermCheck.Payload.changed_perm
