# Research and contributions for SerialTag-32

27 December 2026 · v1

OpenAI ChatGPT and Codex did most of the research work, including the construction, mathematical arguments, Lean proofs, implementation, tests and preparation of the manuscript, under the direction of Nikita Miropolskiy.

Nikita Miropolskiy specified the goals of a fixed small alphabet, compact binary storage, one sequential controller and natural halting. He guided successive reductions, asked for a critical review of universality, and directed preparation of this article.

ChatGPT and Codex developed the 32-symbol table and the pass, clock, control, resize and stack constructions. They derived the uniform lookup and the distinguishable-output family, implemented and tested the compilers and simulators, and prepared the text and reproducible supplement.

## Scope of the evidence

- Sections 4–15 present the simulation and upper bound. Sections 9–12 give the capacity invariant and the two-filter argument. Section 13 supplies the compiler used for the length bound.
- Section 16 gives a counting argument for exact output. An encoder may inspect both data and program. A reduction to a yes/no question alone is outside this argument.
- Sections 17–18 distinguish the compact examples, their accelerated trajectories, and literal local checks. The full-size trajectories up to the report use the pass identities.
- Section 19 describes the [Lean proofs](https://github.com/nikat/ai-math-results/tree/565adda01a020638b0099c8e2f10af8432be14a4/results/2-tag/lean/SerialTag32/README.md) by ChatGPT and Codex. The compact controller uses the same production table and an alternative instruction lookup. The proof establishes the two theorems without asserting equality with the experimental schedules.
- The standard tape simulation in Section 2 and the comparisons in Section 3 are external to Lean. No independent review or priority claim is recorded.

The [proof revision](https://github.com/nikat/ai-math-results/tree/565adda01a020638b0099c8e2f10af8432be14a4/results/2-tag) includes the experimental compilers and example scripts.
