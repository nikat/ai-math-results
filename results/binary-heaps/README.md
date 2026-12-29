# Binary heaps

How many comparisons suffice on average to turn a uniform permutation of distinct keys into a binary max-heap? The output has a complete shape with the last level filled from the left. Every comparison through completion counts.

See the [paper and available editions](papers/README.md).

The [Lean development](HeapBounds/Main.lean) identifies the limsup of the optimal comparison count per key with the limit on perfect sizes. A strict improvement is equivalent to the existence of a single finite comparison tree with an explicit allowance for joins.

[Theorem 2 in Lean](HeapBounds/AdaptiveConstruction.lean) proves that an admissible deterministic family has limiting mean between 1.518976305912613 and 1.518976305944523 comparisons per key. Its limit bounds the optimal limsup from above. The formal proof uses product quotas on the upper layers. The [formalization report](FORMALIZATION.md) explains the schedule and the exact series for this coefficient. The [Python experiments](experiments/average-case/README.md) and [verification notes](VERIFICATION.md) give additional checks.

- Run `make check` for the Lean project and short arithmetic and routing checks.
- Run `make kernel` to replay the Lean modules in batches.
- Run `make replay` for comparison counts, input permutations, symbolic paths and regression tests.
- Run `make audit` for the four numerical certificate rows and `make recompute` for the original full calculation.
- Run `make charges` to regenerate and compare the 1,492 retained signed terms.

ChatGPT and Codex did most of the research, implementation, proofs and writing under the direction of Nikita Miropolskiy.
