import DualColoring.BoundedStandard
import DualColoring.BoundedExamples
import DualColoring.MachineTheorem
import DualColoring.MachineExamples
import DualColoring.WordDecision
import DualColoring.UniformRefined
import DualColoring.UniformTape

/-!
# Dual Coloring

The bounded-word theorem is DualColoring.Uniform.Bounded.word_ram_trial.
It bounds the number of deterministic transitions from the actual
input to the terminal bit. The reference implementation, two alternative
field backends, and the earlier straight-line result are also imported.
See VERIFICATION.md for the exact computational models.
-/
