# Research contributions

OpenAI ChatGPT and Codex did most of the research work, including the construction, proof development, Lean adaptation, finite checks and manuscript, under the direction of Nikita Miropolskiy. Miropolskiy set the two numerical targets, requested a redesign of the restart and directed adversarial testing and formal verification. Separate Codex agents examined the arithmetic argument, the physical machine and possible state reductions.

## Foundations

The construction follows the worm dynamics used in Kapila's [analysis of the 51-state beeper](https://hexagonmath.org/2611.00281v1). [Mira Cult](https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers) supplied the Stair26 reference tables and simulation architecture, the PA calculus, trace formulas, ordinal analysis, growth and simulation theorems. The earlier M27 and M28 already support unrestricted digits with padding. The duplicated state for the companion follows the upstream method.

Mira Cult’s five-symbol [Stair-36](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers/extensions/stair36/PROOF.md) also has unrestricted digits, the same positive update without padding and a linear restart. It has 11 working states and 36 defined arms. Its restart sends a zero word of length z to [z+1] in 2z+5 moves.

The 19 modules in [BeeperPA](../../../lean/BeeperPA/) retain their upstream contents. The Guard proof adapts the zipper representation, the comparison and copy proofs, trajectory construction and projection from that development. See [upstream attribution](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers/ATTRIBUTION.md) and the [MIT notice](../../../Mira-Cult-MIT.txt).

## This edition

Guard25 implements the positive update with 25 states on a binary tape. Its moving 01 guard supports a restart to [z+2] in 12z+42 moves. The leftward sweep restores any residual cleared pairs. The same guard test ends copying and supports restart without extra padding. The written proof gives a comparison invariant, a rotating queue description and a quadratic dispatch bound. The Lean development verifies both literal programs, the unrestricted comparison and restart, and the two independent sentences. It also separates every pair of rows under the stated quotient condition. An additional finite search tests a larger family of local changes. Neither argument rules out redesigned programs.
