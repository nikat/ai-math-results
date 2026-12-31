# Binary heaps

How many comparisons suffice on average to turn a uniform permutation of distinct keys into a binary max-heap? The output has a complete shape with the last level filled from the left. Every comparison through completion counts.

See the [paper and available editions](papers/README.md).

The two [formal theorems](HeapBounds/AdaptiveRate.lean) give convergence of the optimal mean per key and a separate deterministic family whose limiting mean lies in [1.5189763059147676622, 1.5189763059149868007]. This family saves about 633.57 comparisons per million keys relative to [Long's algorithm](https://hexagonmath.org/2612.00774v1) in the limit. The optimum may be smaller.

A perfect block with $k$ levels certifies a strict bound after adding $k+\lceil\log_2(k+1)\rceil+2$ comparisons. [Binary insertion](HeapBounds/Sift.lean) finds the stopping point along the path of winning children. The [packing argument](HeapBounds/PackBound.lean) gives a test on any size. The [formalization report](FORMALIZATION.md) explains the adaptive schedule and the exact series for the coefficient. See the [verification guide](VERIFICATION.md) and [Python experiments](experiments/average-case/README.md) for additional checks.

- Run `make check` for the Lean project and short arithmetic and routing checks.
- Run `make kernel` to replay the Lean modules in batches.
- Run `make replay` for comparison counts, input permutations, symbolic paths and regression tests.
- Run `make audit` for the four numerical certificate rows and `make recompute` for the original full calculation.
- Run `make charges` to regenerate and compare the 1,492 retained signed terms.

ChatGPT and Codex did most of the research, implementation, proofs and writing under the direction of Nikita Miropolskiy.
