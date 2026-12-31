import DualColoring.BoundedStandard
import DualColoring.BoundedExamples
import DualColoring.MachineTheorem
import DualColoring.MachineExamples
import DualColoring.WordDecision
import DualColoring.UniformRefined
import DualColoring.UniformTape
import DualColoring.DirectTheorem

/-!
# Dual Coloring

The constructive trial is DualColoring.Direct.constructive. It returns a
finite coloring and meters its table and graph passes on fair bits.
The bounded-word theorem is DualColoring.Uniform.Bounded.word_ram_trial.
It bounds the number of deterministic transitions from the actual
input to the terminal bit. The reference implementation, two alternative
field backends, and the earlier straight-line result are also imported.
See VERIFICATION.md for the exact computational models.
-/
