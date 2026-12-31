# Research and verification record

OpenAI ChatGPT and Codex did most of the research, proof development, formalization, testing and writing under the direction of Nikita Miropolskiy. The goals for this edition were a shorter self-contained argument and a stronger algorithmic result.

## Mathematical changes

Put the edge weights in the input coefficient table, leaving the target generators independent of those weights. Each coordinate map then has an explicit inverse. A monic polynomial with the earlier labels as roots proves that every pivot is nonzero. The graph can keep any fixed order. A simple edge threshold gives a deterministic matching when the complement is dense. Otherwise removing isolates leaves at most twice the number of complement edges.

A power sum assigns each numbered edge its weight. In a product of as many sums as variables, a monomial using every variable must use one factor for each. This distinguishes a partition and gives the short random tape. Retaining the complete array during recovery allows a rejected low slice to be removed by addition. The sample values never change.

## Formal verification

The proof uses Lean 4.37.1 and its standard library. It reuses the graph reduction, square-zero algebra, explicit quadratic field tower and ranked product. The new modules establish the coordinate and pivot identities, counting argument, compiler, decoder, bit reader, graph branches, output permutation and work bound. The finite tape space is used only for counting. The trial itself reads a Boolean list.

The graph and table work model charges scans, dense passes, coding, recursive arithmetic and restoration. The proof also preserves the preceding bounded-word theorem on its decision program. Tests exercise both algorithms. The audits and examples provide automated verification. See the [edition overview](README.md) and [scope](../../../VERIFICATION.md) for the declarations and commands.
