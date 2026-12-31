# Verification of recovery from a supplied chain

## Oracle model

A table on n labels assigns a real number to every subset. A deterministic tree asks for a subset and branches on its exact value. Each internal node traversed costs one query. Trees may depend on the supplied chain. They have no access to the hidden table beyond the replies. A decoder turns an output into a predicate on subsets. Recovery is correct when the predicate agrees with membership in the minimizing family on every subset.

The input chain consists of k + 1 nested sets. Every set in the chain minimizes the table and every minimizing set comparable with all of them occurs in the chain. The algorithm derives the fixed coordinates and the indivisibility of each difference from this definition. Its query bound is uniform over the ambient dimension. The lower bound assumes each difference is nonempty and holds separately for every such fixed chain. The minimum can be known in advance on the lower-bound inputs.

## Main claims

All names below are in the namespace `ChainRecovery`. The [root module](lean/ChainRecovery.lean) proves `quarter` by combining `upper_blocks` and `lower_blocks`.

| Declaration | Scope |
| --- | --- |
| [upper_blocks](lean/ChainRecovery/Blocks.lean) | A single family of deterministic trees works for every accuracy and every legal input. For each ε > 0 the cost is at most (1/4 + ε)k² for all sufficiently large k. |
| [upper_blocks_known and upper_blocks_explicit](lean/ChainRecovery/Costs.lean) | Finite bounds for each integer L ≥ 2, with and without the common minimum value. The latter counts the extra query. |
| [Hard.finite_lower](lean/ChainRecovery/Random.lean) | On ternary prefix instances, a lower bound from all matchings of any prescribed size and the exact number of binary records with a bounded number of positive answers. |
| [lower_explicit and lower](lean/ChainRecovery/Lower.lean) | The quantitative and asymptotic lower bounds already hold for prefix chains with values in {0, 1, 2} and common minimum zero. |
| [lower_blocks_explicit and lower_blocks](lean/ChainRecovery/FixedChain.lean) | With p = ⌊k²/4⌋, success within q queries with probability at least s on each input requires q ≥ p − 1 − 2√(p(k+1)(−log s)). In particular every fixed s > 0 requires q ≥ (1/4 − ε)k² eventually. |
| [expected_lower_blocks](lean/ChainRecovery/FixedChain.lean) | For each prescribed strict chain, one fixed admissible input gives expected cost at least s(p+1) − 1, with no cap and with integrable costs. |
| [expected_upper_blocks](lean/ChainRecovery/Costs.lean) | A two-outcome random choice achieves per-input success at least s and expected cost at most (s/4 + ε)k² eventually. |

Randomness is represented by a family of deterministic trees indexed by a random seed. [Law](lean/ChainRecovery/Random.lean) specifies expectation on integrable observables through constants, finite addition and monotonicity. These properties suffice for the finite sums in the proofs. The file includes point masses and arbitrary finite mixtures. Any probability space with integrable observables and the stated expectation laws fits the same abstract interface. For the budget bound only the success indicators need be integrable. The probability concerns the joint event of being correct and spending at most q queries. There is no bound on the cost of failure. The expected-cost statement instead counts all queries. An infinite expected cost already exceeds the claimed finite lower bound.

## How the proof works

The [core](lean/ChainRecovery/Core.lean) characterizes minimizing sets by strict implications and implements a test of a whole group by one original query. The [graph argument](lean/ChainRecovery/Graph.lean) turns two applications of a rectangular count estimate into a bound on triangles and hence on the number of individual tests.

The construction of the groups uses [finite partitions](lean/ChainRecovery/Groups.lean), [weighted squared-error descent](lean/ChainRecovery/Columns.lean) and a [uniform estimate](lean/ChainRecovery/Screen.lean) valid before the current row is known. [Weight updates](lean/ChainRecovery/Weights.lean) and [query accounting](lean/ChainRecovery/Planning.lean) establish the rectangle estimate simultaneously for all subsets. The [solver](lean/ChainRecovery/Solver.lean) assembles these decisions into a query tree independent of the table. The [asymptotic argument](lean/ChainRecovery/Upper.lean) chooses the best finite parameter as a function of the dimension.

The [hard tables](lean/ChainRecovery/Tables.lean) are proved submodular by a direct inequality for arbitrary pairs. [Counting](lean/ChainRecovery/Counting.lean) counts matchings by insertion and deletion. [Transcripts](lean/ChainRecovery/Transcripts.lean) counts distinguishable inputs for an arbitrary decoder. The [empty matching argument](lean/ChainRecovery/Expected.lean) handles expected cost. The [embedding](lean/ChainRecovery/Embedding.lean) transfers hard prefix instances to any prescribed strict chain. An explicit correction to each oracle reply preserves both the success event and the number of queries. The embedded tables may take more than three values.

The upper bound uses unrestricted computation between queries. Lean constructs decision trees by classical choice and proves their costs and correctness. This is a query-complexity theorem. There is no claim about the cost of constructing a tree, the cost of finding a chain, or the number of adaptive rounds.

## Reproduction

Use the pinned [Lean toolchain](lean-toolchain) and [Mathlib revision](lakefile.toml), Make and Python 3.11 or later with assertions enabled. The Python checks use only the standard library.

- `make quick` exercises the [finite tests](scripts/check.py) on small instances.
- `make check` runs the small tests, builds the Lean library and [prints the declarations and their axioms](scripts/Statements.lean).
- `make replay` runs the larger deterministic sample. It checks every order compatible with the supplied label order through six elements, additional seeded instances through 45 elements, all matching tables through ten elements, and all strict chain shapes up to relabeling through six elements with their matching embeddings. The test uses small group and chunk parameters to exercise the intermediate inequalities.
- `make audit` exports the main statements and their dependencies, then replays the export through Lean's kernel and Lean4Lean. This optional step needs `leanexport`, `leanchecker` and `lean4lean` from the toolchain.

All audited proofs use at most `propext`, `Classical.choice` and `Quot.sound`. The finite tests are independent diagnostics. No result of an executable test is assumed by Lean.

OpenAI ChatGPT and Codex did most of the research and verification under the direction of Nikita Miropolskiy.
