# Adaptive comparisons for binary heap construction

**Nikita Miropolskiy · Second edition · 31 December 2026**

[Paper](HeapBounds.pdf) · [TeX](main.tex) · [Supplement](HeapSupplement.pdf) · [Supplement source](supplement.tex) · [Contributions and comparison](research-summary.md)

The limiting mean of the construction is between 1.5189763059147676622 and 1.5189763059149868007 comparisons per key on uniform permutations of distinct keys. This gives an upper bound on the optimum. The optimal mean per key converges on all complete sizes.

## The two theorems

Both statements in [AdaptiveRate.lean](../../../HeapBounds/AdaptiveRate.lean) are unconditional. The [formal source](https://github.com/nikat/ai-math-results/tree/30f5c1ab736ce960f2a9499d0cc7d31ca19f8efc/results/binary-heaps) includes the full comparison model and the dependencies of each statement.

| Paper | Lean declaration in `HeapBounds` | Guarantee |
| --- | --- | --- |
| Theorem 1 | `finite_certificate_v2` | The perfect-size sequence with reserve $k+\lceil\log_2(k+1)\rceil+2$ decreases weakly to the all-size optimum. A finite test also works on arbitrary complete sizes. |
| Theorem 2 | `adaptive_v2` | One deterministic family attains the stated limiting mean. Every sufficiently large perfect block height $k$ gives a bound of $1.518976305915n+2^k$ for every $n$. |
| Section 7 | `PerfectCost.second_term`, `Sift.all_sizes` | A logarithmic saving on perfect inputs and an all-size upper bound with explicit dependence on the height. |

The programs are finite comparison trees indexed by input size. The proof counts each comparison, including deferred work. It places no resource bound on generating the trees. The experimental array implementation uses a different pairing schedule.

## Reproduction

From the [topic directory](../../../README.md), use the pinned Lean 4.37.1 project and run

```sh
make check
make kernel
```

The [verification guide](../../../VERIFICATION.md) gives the additional replay and arithmetic commands. All the new Lean modules are part of the same build. From this edition directory, with Python 3.11 or later and assertions enabled, run

```sh
python3 -B check_v2.py
python3 -B check_lean.py
python3 -B check_tail.py --height 64
python3 -B check_second_order.py
python3 -B check_support.py
```

The first command rebuilds the local prices and eight-term sum. The second compares with the formal inputs and the earlier edition. With `--quick` it reads the local prices directly. The other commands check the two-height calculation, the routing and digit estimates, and support counts for finite populations. Use a complete checkout to run all comparisons.

## Scope of the supplement

- The [second term](second-order.md) on perfect inputs is proved in Lean. The separate construction using one population across unequal sides has a paper proof. Its digit bounds, including the characterization by adjacent bits, routing and finite cost comparison are formalized. The remaining interpretation of populations and comparison trees on unequal sides is explained in that note.
- The [two-height estimate](two-heights.md) and the constant term for limiting frequencies have formal proofs. Convergence of the bounded error of the actual comparison program remains open. The extra decimals obtained by evaluating the two finite sums are rational calculations outside Lean.
- The [explicit block](finite-block.md) and [smaller block sizes](support.md) require additional inventory estimates on paper. The formal statements for 189 and 215 levels assume the stated accounting bounds. Neither main theorem uses them.

OpenAI ChatGPT and Codex did most of the research, proofs, calculations and writing under the direction of Nikita Miropolskiy.
