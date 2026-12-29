# Binary heaps

How many comparisons suffice on average to turn a uniform permutation of distinct keys into a binary max-heap? The output has a complete shape with the last level filled from the left. Every comparison through completion counts.

See the [paper and available editions](papers/README.md).

[Theorem 2 in Lean](HeapBounds/AdaptiveConstruction.lean) proves that an admissible deterministic family has limiting mean between 1.518976305912613 and 1.518976305944523 comparisons per key. Compared with [Long’s algorithm](https://hexagonmath.org/2612.00774v1), the limiting saving is about 633.57 comparisons per million keys. The formal proof uses product quotas on the upper layers. The [formalization report](FORMALIZATION.md) explains the schedule and the exact series for this coefficient. The [Python experiments](experiments/average-case/README.md) and [verification notes](VERIFICATION.md) give additional checks.

[Theorem 1 in Lean](HeapBounds/Main.lean) gives a finite criterion for strict bounds on the optimal limsup using [Long’s perfect-tree argument](https://hexagonmath.org/2612.00775v1). Long proves convergence over all input sizes.

- Run `make check` for the Lean project and short arithmetic and routing checks.
- Run `make kernel` to replay the Lean modules in batches.
- Run `make replay` for comparison counts, input permutations, symbolic paths and regression tests.
- Run `make audit` for the four numerical certificate rows and `make recompute` for the original full calculation.
- Run `make charges` to regenerate and compare the 1,492 retained signed terms.

ChatGPT and Codex did most of the research, implementation, proofs and writing under the direction of Nikita Miropolskiy.
