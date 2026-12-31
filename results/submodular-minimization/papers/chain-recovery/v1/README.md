# Recovering all submodular minimizers from a maximal chain

**Nikita Miropolskiy** · [ORCID](https://orcid.org/0009-0002-7493-5514) · 30 December 2026 · v1

[PDF](main.pdf) · [LaTeX](main.tex) · [Metadata](edition.json) · [Research contributions](research-summary.md)

Given an inclusion-maximal chain of submodular minimizers with k strict steps, a deterministic algorithm recovers the entire minimizing family in (1/4 + o(1))k² additional exact value queries. This constant is sharp for every prescribed chain, even for randomized algorithms required to finish correctly within their budget with any fixed positive probability on each input. For worst-input expected cost and success probability at least s, the sharp constant is s/4.

## What the chain supplies

Every minimizing set contains the first chain member and is contained in the last. Each difference of consecutive members is indivisible. The algorithm learns which blocks force the inclusion of others. It uses the given chain and unrestricted computation between adaptive queries. Finding a chain from an arbitrary value oracle is a separate task.

## Formalization

The [main theorem](../../../lean/ChainRecovery.lean) is `ChainRecovery.quarter`. It fixes a deterministic strategy before the table is specified and allows arbitrary randomized decoders in the lower bound. The [verification guide](../../../VERIFICATION.md) maps the finite and asymptotic bounds to Lean declarations and gives the reproduction commands.

[Proof revision](https://github.com/nikat/ai-math-results/tree/eb1a4cdee9307cd457685e393411c83863a44a30/results/submodular-minimization)

## Contributions and license

OpenAI ChatGPT and Codex did most of the research work under the direction of Nikita Miropolskiy. They developed the adaptive grouping algorithm, the graph argument, the matching lower bound and the prescribed-chain reduction, and wrote the Lean proofs, finite checks and manuscript.

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
