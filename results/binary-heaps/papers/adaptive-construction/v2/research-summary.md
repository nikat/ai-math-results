# Research and verification record

Nikita Miropolskiy directed the work. OpenAI ChatGPT and Codex did most of the research, including design of the comparison program, proof development, numerical experiments, formalization, testing and manuscript preparation. This record distinguishes the original construction from the new arguments in the second edition.

## What changed since the [first edition](../v1/README.md)

The problem and the limiting construction are the same. We keep the comparison model of [Long's upper bound](https://hexagonmath.org/2612.00774v1). Long had already proved convergence of the optimum in the [perfect-tree analysis](https://hexagonmath.org/2612.00775v1). The comparison with his coefficient uses his stated numerical interval. All assertions in the two theorems now have direct proofs in the accompanying project.

| Topic | Earlier treatment | Second edition |
| --- | --- | --- |
| Convergence | A perfect-size limit and an all-size limsup in Lean | Cut complete heaps into perfect components. Repack several copies in columns, using each known parent comparison. The resulting finite error is $O(\log n\log\log n)$. |
| Perfect witness | Reserve $2(k+2)$ | Follow the winning children and find the insertion position by binary search. The reserve becomes $k+\lceil\log_2(k+1)\rceil+2$. The extension of a witness to arbitrary sizes uses one small remainder tree. |
| Choice of pairs | The manuscript and the formal witness used different schedules | Use the same product quotas throughout the proof. Count only the entries assigned to the specified roles. Conditional independence in a single batch gives convergence in mean. |
| Price calculation | Four groups of rounded word probabilities and increments | Count low visits and use eight terms in the paper. For a separate formal enclosure, retain the previous terms and charge lost mass together with lost word length. |
| Finite-size terms | The limiting coefficient was the main estimate | A bias estimate yields the second term on perfect sizes. The perfect-side savings pay for the path comparisons on arbitrary sizes. |

## How to read the verification

[AdaptiveRate](../../../HeapBounds/AdaptiveRate.lean) states the two theorems. [Sift](../../../HeapBounds/Sift.lean) proves agreement with ordinary sifting on each input, including ties. [SiftFinite](../../../HeapBounds/SiftFinite.lean) gives the additive term for a witness. [PackBound](../../../HeapBounds/PackBound.lean) controls the loss on a complete tree and [AllSizes](../../../HeapBounds/AllSizes.lean) proves convergence of the optimum. The perfect witness may be replaced by an optimum for that size when constructing an upper bound. All programs use the actual labels of the problem.

The adaptive construction pairs blocks using only past comparisons. At a batch boundary, the comparison history determines internal orders on disjoint groups of physical labels. Conditioning on these orders leaves uniform shuffles between groups. The proof keeps the joint event of acceptance and the state after the visit. Assigning mass independently to these two quantities would change the law of the next pass. The [formalization report](../../../FORMALIZATION.md) records the intermediate declarations, the integer allocation rules and the finite-population convergence argument.

The [eight-term identity](../../../HeapBounds/Compression.lean) uses the same truncated cost as the [formal enclosure](../../../HeapBounds/ShortGrid.lean). The paper evaluates the finite terms by rational arithmetic. The formal proof uses signed contributions with an affine bound on the omitted words. Both routes give the displayed interval for the construction. The lower endpoint gives no lower bound on other algorithms.

The [perfect-size bias proof](../../../HeapBounds/PerfectCost.lean) and [binary joins](../../../HeapBounds/SiftAll.lean) control section 7. Three additional calculations have narrower formal scope. The sharp logarithmic range for one population on all sizes uses the comparison interpretation in [the second-term note](second-order.md). The block heights in [the support note](support.md) use an inventory estimate for the concrete program. The extra digits in [the accelerated estimate](two-heights.md) use an external evaluation of the two finite sums. The formal bounds on the second term, the error of the acceleration and the two main theorems are independent of these additional calculations.

The Python array builder illustrated in the first edition serves as a separate experiment. There is no claim of equality of its comparison paths with those of the product-quota witness.
