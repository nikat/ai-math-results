# Research and verification record

OpenAI ChatGPT and Codex did most of the research, including algorithm design, the Lean proofs, the numerical checks and the manuscript, under the direction of Nikita Miropolskiy. The author set the problem, selected the comparison with Long's bound, directed the search beyond a fixed schedule of two descent rules and requested a reproducible manuscript with a Lean formalization.

## Research

The starting point was Christopher D. Long's [upper-bound paper](https://hexagonmath.org/2612.00774v1). We kept the same comparison model. An early modification changed the order of two insertion tests. The larger improvement came from matching partial orders, leaving work outstanding in selected subtrees and choosing an additional comparison on some first subsequent visits. The working sizes were extended through 127, 255 and 511. Evaluation uses comparison probabilities and rational error bounds. Simulations were used as regression tests.

Long’s [second paper on heap construction](https://hexagonmath.org/2612.00775v1), Theorem 1 and Section 2, proves convergence of the optimum per key over all sizes. Our Theorem 1 uses the perfect-size argument with an explicit allowance for joins. The adjusted sequence differs from Long’s by 2^(1−k) at k levels. Its infimum gives the same rate, and finite attainment gives the strict witness criterion. Lean verifies this limsup formulation. The numerical improvement in Theorem 2 comes from the adaptive construction.

## Checks and formalization

The proof audit examined the conditional orders after moves, the two-stage insertion rule, the marginal prices under adaptive pairing, completion after a second descent and the rounding of signed weights. The proof charges the ordinary continuation before the next choice of pairs. This avoids assuming that the visible label identifies every pending first visit. The estimate for completion in a 63-key block uses the explicit bound of 51.

The Lean proof constructs comparison trees from the bottom blocks to the finished heap. A comparison history fixes a forest of relations. The proof identifies the compatible permutations with its linear extensions, which gives the conditional law of the next batch of marks. It verifies the population updates, expected charges, numerical enclosure and passage to arbitrary input sizes.

One point required special care. Two representations of a held 31-key output can exchange the stored order of two children. Raw output equality fails on a reachable example. The proof instead establishes equality of the comparison fee and of expectations of the swap-invariant tests used by the subsequent schedule. At the upper levels the formal witness uses product quotas in all active pools. The formal claim concerns existence of the stated comparison family. It does not establish equivalence to the Python implementation. No outside peer review is reported.

The [public proof revision](https://github.com/nikat/ai-math-results/tree/dd4d4d49e1ec61ae05d8a7cb3c1536170724e114/results/binary-heaps) contains the formal development and the reproducibility scripts for this edition.
