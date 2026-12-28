import DualColoring.MachineCore
namespace DualColoring.Uniform.Machine
open Square Convolution
def decodeMask : Nat → Nat → Mask
  | 0, _ => []
  | t+1, i => if i < 2^t then decodeMask t i else t :: decodeMask t (i-2^t)

theorem decodeMask_at {t i : Nat} (hi : i < 2^t) :
    (masks (layout t))[i]? = some (decodeMask t i) := by
  induction t generalizing i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    rfl
  | succ t ih =>
    rw [layout_succ,masks,decodeMask]
    split
    · rw [List.getElem?_append_left (by rw [size_masks]; assumption)]
      exact ih ‹_›
    · rw [List.getElem?_append_right (by rw [size_masks]; omega), size_masks,
        List.getElem?_map, ih (by rw [Nat.pow_succ] at hi; omega)]
      rfl

theorem decoding (t : Nat) :
    (List.range (2^t)).map (decodeMask t) = masks (layout t) := by
  apply List.ext_getElem
  · simp [size_masks]
  intro i h _
  have hi : i < 2^t := by simpa using h
  simp only [List.getElem_map,List.getElem_range]
  exact (List.getElem_of_getElem? (decodeMask_at hi)).choose_spec.symm

end DualColoring.Uniform.Machine
