import DualColoring.BoundedSimple
import DualColoring.BoundedArrays
import DualColoring.BoundedFold

/-! Every bounded program is simulated on the word heap with the same
transition budget. The proof is uniform in both dimensions and the width. -/
namespace DualColoring.Uniform.Bounded.VM

theorem simulate {w : Nat} (n k : Word w) {b : Bool} (c : Code b) : Sim n k c := by
  induction c with
  | arg => exact sim_arg n k
  | lit i => exact sim_lit n k i
  | bound d => exact sim_bound n k d
  | «calc» o _ _ _ hx hy hz => exact sim_calc o hx hy hz
  | up _ hx => exact sim_up hx
  | use _ _ hx hf => exact sim_use hx hf
  | save _ _ hx hf => exact sim_save hx hf
  | build d _ _ hx hf => exact sim_build d hx hf
  | map d _ _ hx hf => exact sim_map d hx hf
  | fold d _ _ _ hx hz hf => exact sim_fold d hx hz hf
  | dense _ _ ht hf => exact sim_dense ht hf

end DualColoring.Uniform.Bounded.VM
