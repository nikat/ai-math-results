import MSSC.Convolution

/-!
An executable specification for small instances. For each output it scans
all masks and keeps exactly the submasks. The minimum is taken over a
nonempty list, so arbitrary signed inputs require no sentinel value.
-/

namespace MSSC

variable {n : Nat}

def cutCosts (f g : Table n) (s : Index n) : List Int :=
  ((List.finRange (2 ^ n)).filter (fun a => decide (Valid s a))).map
    (fun a => f a + g (other s a))

theorem mem_cutCosts (f g : Table n) (s : Index n) (c : Int) :
    c ∈ cutCosts f g s ↔ ∃ a, Valid s a ∧ f a + g (other s a) = c := by
  simp [cutCosts, List.mem_finRange]

theorem cutCosts_ne_nil (f g : Table n) (s : Index n) : cutCosts f g s ≠ [] := by
  obtain ⟨a, ha⟩ := hasCut s
  exact List.ne_nil_of_mem
    ((mem_cutCosts f g s (f a + g (other s a))).mpr ⟨a, ha, rfl⟩)

/-- Exact reference result, independent of any weight bound. -/
def reference (f g : Table n) : Table n :=
  fun s => (cutCosts f g s).min (cutCosts_ne_nil f g s)

theorem referenceConvolution (f g : Table n) : Convolution f g (reference f g) := by
  intro s
  constructor
  · exact (mem_cutCosts f g s _).mp (List.min_mem (cutCosts_ne_nil f g s))
  · intro a ha
    exact List.min_le_of_mem
      ((mem_cutCosts f g s (f a + g (other s a))).mpr ⟨a, ha, rfl⟩)

/-- Any implementation that satisfies the specification agrees pointwise
with the executable reference. -/
theorem Convolution.eq_reference {f g out : Table n} (h : Convolution f g out) :
    out = reference f g := by
  funext s
  obtain ⟨⟨a, ha, hca⟩, lower⟩ := h s
  obtain ⟨⟨b, hb, hcb⟩, least⟩ := referenceConvolution f g s
  exact Int.le_antisymm (hcb ▸ lower b hb) (hca ▸ least a ha)

theorem certified_eq_reference {β : Nat} {f g : Table n} {z o : Flags n}
    (hf : Bounded β f) (hg : Bounded β g) (ev : Certified β f g z o) :
    recover β z o = reference f g :=
  (certifiedConvolution hf hg ev).eq_reference

-- Both tables are indexed in mask order 00, 01, 10, 11.
#guard (List.finRange 4).map (reference (n := 2)
  (fun a => [2, -4, 3, 1][a.val]!)
  (fun a => [-1, 5, -6, 7][a.val]!)) == [1, -5, -4, -10]

end MSSC
