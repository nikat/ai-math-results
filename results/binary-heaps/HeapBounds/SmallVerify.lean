import HeapBounds.SmallDigits

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false

def fields : List Pay :=
  [.normal,.zero,.inc1,.inc2,.price,.vacancy,.g0,.g1,.g2,.adj1,.adj2,.on,.oi1,.oi2,.oa1,.oa2]

theorem covers (z : Pay) : z ∈ fields := by cases z <;> decide

def within (i : ℕ) (z : Pay) :=
  decide ((digit (packed i z) 0 : ℤ) = data i z) &&
  (List.range 9).all (fun k => decide (digit (packed i z) k ≤ bound))

def compareRow (i : ℕ) (r : Row) (z : Pay) :=
  Nat.beq (dot (fun j => packed j z) r % span^8) (2352 * (packed i z / span))

def validRow (i : ℕ) :=
  match generate 35280 i with
  | none => false
  | some r => Nat.beq (size r) 35280 && r.all (fun p => decide (p.1 < 240)) &&
      fields.all (within i) && fields.all (compareRow i r)

def group (i : ℕ) :=
  ((List.range 20).map fun j => 20*i+j).all validRow

theorem bounds {i : ℕ} (h : validRow i = true) (z : Pay) :
    (digit (packed i z) 0 : ℤ) = data i z ∧
    ∀ k ≤ 8, digit (packed i z) k ≤ bound := by
  unfold validRow at h
  split at h
  · contradiction
  · simp only [Bool.and_eq_true] at h
    have b := h.1.2
    have w := List.all_eq_true.mp b z (covers z)
    rw [within,Bool.and_eq_true] at w
    exact ⟨of_decide_eq_true w.1,fun k hk => of_decide_eq_true
      (List.all_eq_true.mp w.2 _ (List.mem_range.mpr (by omega : k < 9)))⟩

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
