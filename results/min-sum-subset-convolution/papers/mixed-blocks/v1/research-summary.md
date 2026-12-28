# Research summary

## Question

Can an algorithm for exact min-sum subset convolution reduce the exponential cost of testing many different splits of the same block? The weight bound is exponential in the bit length, and the desired dependence on that length is polynomial.

## Method

Use the two whole local subsets as input indices. A split appears in the output index. One power of the resulting integer tensor performs the local products for all split combinations in a batch of rows. The reduction removes moving terms by matching lists, accounts for stationary multiplicity and checks a nonnegative first moment before replaying the bit tags.

The candidate time base falls from 2.80873497 in [the row-sharing preprint](https://hexagonmath.org/pdf/2612.06592v1) to 2.79823. The space base rises from 2.57998897 to 2.588. The local scale is fixed at 10^15. These comparisons concern exponential rates only.

## What is explicit

The partition algorithm builds coefficient tables for each power from histogram classes by solving integer systems. Analysis of the rate uses [Yan and Gan, Theorem 1.1 and Corollary 1.2](https://hexagonmath.org/pdf/2612.05934v1). The argument gives no small power meeting the budget and no numerical onset. The fixed-block theorem in Lean proves the transfer for supplied decompositions. The separate profile theorem makes its external rank premise explicit.

## Formal progress

The prime generator and the two-stage collision estimate are checked in Lean. Minimizing observed counts gives the required contraction on explicit lists. At most half the open groups survive each round. The theorem covers overlapping groups and multiple original outputs in one group. Integer factor lists also have a verified evaluator and transpose identity.

The RAM suffix reads three values per output and writes the decoded table. It first halts after $18\cdot 2^n+1$ instructions and does not grow the allocated space. The proof that an efficient producer suffices includes the time spent in the suffix. No instruction bound of the proposed size has been proved for the earlier stages.

## Review priorities and plans for version 2

1. Check coverage, including rounding and the number of permutations.
2. Review the correction lists, the use of all cells in a filter trial, and the transpose when the original output is an input role.
3. Verify the tensor format, the linear-system generator and the uniform cost of its factored maps. Independently review the use of the external rank theorem.
4. Check the rate certificate and sublinear overheads against the machine model.
5. Implement and verify the efficient record producer in `MSSC.RAM.Producer`, or give a direct proof of `MSSC.MainClaim`. Audit the statement against the manuscript before releasing version 2.

## Contributions

OpenAI ChatGPT and Codex did most of the research work, including the construction, the partial Lean formalization and the manuscript, under the direction of Nikita Miropolskiy.
