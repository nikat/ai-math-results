# Research contributions

OpenAI ChatGPT and Codex did most of the research work under the direction of Nikita Miropolskiy. They developed the adaptive grouping algorithm, the graph argument, the matching lower bound and the prescribed-chain reduction, and wrote the Lean proofs, finite checks and manuscript.

Nikita Miropolskiy directed the search for stronger query bounds and shorter self-contained proofs for submodular minimization, followed by full formal verification. ChatGPT and Codex identified the additional cost of recovering all minimizers from a supplied chain as a separate problem with a gap in the leading constant.

The upper bound grew out of an analysis of which individual tests can be skipped using transitivity. ChatGPT and Codex proved a triangle bound from two rectangle estimates, designed groups before observing the current row and used multiplicative weights to obtain the estimates simultaneously. They derived the sharper finite choice of parameters and checked the quantifier order by constructing query trees in Lean.

For the lower bound they extended the single-entry construction of Peng and Wu, cited in the paper, to simultaneous changes indexed by matchings. They gave a direct submodularity proof, counted successful records of adaptive algorithms and separated expected cost from success within a budget. They transferred the hard instances to each prescribed chain using a Hamming distance penalty.

ChatGPT and Codex wrote and tested the proof modules, reproduction scripts and manuscript. The deterministic finite checks illustrate the constructions independently of the formal proofs.
