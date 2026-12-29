import HeapBounds.RollRows

/-! A single integer panel represents the sum over a list of weighted
pairs. Update the panel after summing over states, so the repeated low
transition does not need to visit the histogram again. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


open HeapBounds.Truncation.Concrete.Count.Roll.Small (index unrank)

abbrev Tensor := ℕ → ℕ → Data

def Sound (s : ℤ) (v : Tensor) :=
  ∀ x, index x < 240 → ∀ i, i ≤ 8 → ∀ z, (v (index x) i z : ℝ) = s * amount x i z

def Compatible (s : ℤ) (v : Tensor) :=
  ∀ x, x < 240 → ∀ i, i ≤ 8 → ∀ z, (v x i z : ℝ) = s * amount (unrank x) i z

theorem compat {s : ℤ} {v : Tensor} (h : Sound s v) : Compatible s v := by
  have e : (List.range 240).all (fun i => Nat.beq (index (unrank i)) i) = true := by
    decide +kernel
  intro x hx
  have u := Nat.beq_eq.mp (List.all_eq_true.mp e x (List.mem_range.mpr hx))
  simpa only [u] using h (unrank x) (by rw [u]; exact hx)

def valid (s : Slips) := s.all fun a => Nat.blt a.1 240 && Nat.blt a.2.1 240

def total (s : ℤ) (v : Tensor) (z : Field) (i j : ℕ) : Slips → ℤ
  | [] => 0
  | (x,y,n)::a =>
    n * cell s (v (index base) 0 .vacancy) z (v x i) (v y j) + total s v z i j a

def backward : Slips → Slips := List.map (fun a => (a.2.1,a.1,a.2.2))

def order (a : Slips) (b : Bool) := if b then backward a else a

theorem reverse_valid {a : Slips} (h : valid a = true) (r : Bool) :
    valid (order a r) = true := by
  cases r with
  | false => exact h
  | true =>
    simp only [valid,order,ite_true,backward,List.all_map,List.all_eq_true] at *
    intro t ht
    simpa only [Function.comp_apply,Bool.and_comm] using h t ht

theorem base_valid : index base < 240 := by decide +kernel

def phase (z : Field) (m i j : ℕ) (x y : X) :=
  grid (low fifteen) (Dist.point x) (Dist.point y) (direct31 (observe z) m) i j

theorem total_eq {s : ℤ} {v : Tensor} (h : Sound s v)
    {a : Slips} (ha : valid a = true) (z : Field) {i j : ℕ} (hi : i ≤ 8) (hj : j ≤ 8) :
    (total s v z i j a : ℝ) = charge s * bill (phase z 0 i j) a := by
  have hb : (v (index base) 0 .vacancy : ℝ) = s * vacancy base := h base base_valid 0 (by decide) _
  induction a with
  | nil => simp [total,bill]
  | cons p a ih =>
    rcases p with ⟨x,y,n⟩
    simp only [valid,List.all_cons,Bool.and_eq_true] at ha
    have e := cell_eq hb z (compat h x (by simpa using ha.1.1) i hi)
      (compat h y (by simpa using ha.1.2) j hj)
    rw [total,bill]
    push_cast
    rw [e,ih ha.2]
    change (n:ℝ)*(charge s*phase z 0 i j (unrank x) (unrank y)) + _ = _
    ring

theorem phase_step (z : Field) (m i j : ℕ) (x y : X) :
    phase z (m+1) i j x y =
      (phase z m i j x y + 15*(phase z m (i+1) j x y + phase z m j (i+1) y x))/31 := by
  have e := advance_grid (Prob.reciprocal 31) (low fifteen) (Dist.point x) (Dist.point y)
    (lowerExact level15) (Exact.point y) (direct31 (observe z) m) i j
  have E : direct31 (observe z) (m+1) =
      (fun a b => (Prob.reciprocal 31).combine (direct31 (observe z) m a b)
        ((low fifteen a).eval (fun t => sym (direct31 (observe z) m) t b))) :=
    funext fun a => funext (direct_step (a := fifteen) (by decide) (observe z) law15 m a)
  unfold phase
  rw [E,e]
  unfold next Prob.half Prob.combine Prob.reciprocal
  push_cast
  ring

theorem bill_step (z : Field) (m i j : ℕ) (a : Slips) :
    bill (phase z (m+1) i j) a =
      (bill (phase z m i j) a + 15*(bill (phase z m (i+1) j) a +
      bill (phase z m j (i+1)) (backward a)))/31 := by
  induction a with
  | nil => simp [bill,backward]
  | cons p a ih =>
    rcases p with ⟨x,y,n⟩
    simp only [backward,List.map_cons,bill] at *
    rw [phase_step,ih]
    ring

theorem backward_order (a : Slips) (b : Bool) :
    backward (order a b) = order a (!b) := by
  cases b <;> simp [backward,order,List.map_map,Function.comp_def]

end
end HeapBounds.Truncation.Concrete.Count.Roll

